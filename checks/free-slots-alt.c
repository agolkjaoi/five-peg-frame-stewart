/* Second implementation of the finite capacity tests, docs/en/free-slots.md.
   Compile separately from free-slots.c. Each child is rebuilt directly
   from the move times and destinations. Every cache hit checks the word. */
#ifdef _WIN32
extern int printf(const char *, ...);
extern void *calloc(unsigned long long,unsigned long long);
extern void exit(int);
extern void free(void *);
extern int fflush(void *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned long long U64;
typedef unsigned char Mask;
enum { W=64, SIZE=1<<22 };
typedef struct { Mask state[W], length, required; } Record;
static Record *memo;
static U64 expanded;
static int pegs, bounds[6], sizes[32];

// Sort columns by their incidence strings. No partition refinement.
static void norm(Mask *a, int n, int reverse, Mask *out) {
    U64 col[5]={0};
    int order[5];
    for(int i=0;i<pegs;i++){
        for(int j=0;j<n;j++){
            Mask s=a[reverse ? n-1-j : j];
            col[i]=(col[i]<<1)|((s>>i)&1);
        }
        int r=i;
        while(r>0 && col[order[r-1]]<col[i]){order[r]=order[r-1]; r--;}
        order[r]=i;
    }
    for(int i=0;i<n;i++){
        Mask s=0;
        for(int j=0;j<pegs;j++)
            if((col[order[j]]>>(n-1-i))&1) s|=1<<j;
        out[i]=s;
    }
}
static int test(Mask *a, int n, int need);

// Rebuild the post-move availability timeline. Scan right to left.
static int child(Mask *a,int n,int need,int *times,int *path,int moves){
    if(need==1)return 1;
    Mask b[W];
    int t=moves, l=0;
    for(int j=n-1;j>=0;j--){
        for(;;){
            int z=a[j]&~path[t];
            if(sizes[z]>=2){
                while(l>0 && (b[l-1]|z)==z) l--;
                if(!l || (b[l-1]&z)!=z){
                    if(l==W)exit(3);
                    b[l++]=z;
                }
            }
            if(t==0 || times[t]!=j)break;
            t--;
        }
    }
    // Reversing the whole residual word preserves feasibility.
    return test(b,l,need-1);
}

static int test(Mask *a,int n,int need){
    if(!n)return 0;
    // For each prefix costing less than need, try all next blocks.
    int cost[W+1];
    cost[0]=0;
    for(int i=1;i<=n;i++)cost[i]=need;
    for(int i=0;i<n;i++){
        if(cost[i]>=need)break;
        int unionMask=0;
        for(int j=i;j<n;j++){
            unionMask|=a[j];
            int k=sizes[unionMask];
            if(k==pegs || cost[i]+bounds[k]>=need)break;
            int v=cost[i]+bounds[k];
            if(v<cost[j+1])cost[j+1]=v;
        }
    }
    if(cost[n]<need)return 0;
    Mask direct[W],back[W];
    norm(a,n,0,direct);norm(a,n,1,back);
    Mask *key=__builtin_memcmp(direct,back,n)<=0?direct:back;
    U64 h=14695981039346656037ULL;
    for(int i=0;i<n;i++) h=(h^key[i])*1099511628211ULL;
    Record *q=memo+(h%SIZE);
    if(q->length==n && need>=q->required && !__builtin_memcmp(q->state,key,n))return 0;
    expanded++;
    // Enumerate the slots as i <= j <= k, then the endpoints.
    int at[4]={0},x[4]={0};
    for(int i=0;i<n;i++){
        at[1]=i;
        for(int r=a[i];r;r&=r-1){
            x[0]=r&-r;
            for(int s=a[i]^x[0];s;s&=s-1){
                x[1]=s&-s;
                if(child(a,n,need,at,x,1))return 1;
                for(int j=i;j<n;j++)if(a[j]&x[1]){
                    at[2]=j;
                    for(int u=a[j]^x[1];u;u&=u-1){
                        x[2]=u&-u;
                        if(child(a,n,need,at,x,2))return 1;
                        for(int k=j;k<n;k++)if(a[k]&x[2]){
                            at[3]=k;
                            for(int v=a[k]^x[2];v;v&=v-1){
                                x[3]=v&-v;
                                if(child(a,n,need,at,x,3))return 1;
                            }
                        }
                    }
                }
            }
        }
    }
    __builtin_memcpy(q->state,key,n);
    q->length=n;q->required=need;
    return 0;
}
int main(void){
    for(int i=1;i<32;i++)sizes[i]=1+sizes[i&(i-1)];
    for(pegs=2;pegs<=5;pegs++){
        int target=(pegs+1)*pegs*(pegs-1)/6;
        Mask all=(1<<pegs)-1;
        expanded=0;
        memo=calloc(SIZE,sizeof(Record));
        if(!memo)return 2;
        if(test(&all,1,target+1))return 1;
        printf("Excluded %d disks on %d pegs, %llu expansions\n",target+1,pegs,expanded);
        fflush(0);
        bounds[pegs]=target;
        free(memo);
    }
    return 0;
}
