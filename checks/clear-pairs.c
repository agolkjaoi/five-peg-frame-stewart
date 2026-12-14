/* Projection test for disks which clear every traversed pair together
   with all smaller disks at some time. See docs/en/offset-six.md.
   The word representation and compression are shared with free-slots.c.
   No partition bound or assumption on the answer is used here. */
#ifdef _WIN32
extern int printf(const char *, ...);
extern int fflush(void *);

extern void *calloc(unsigned long long,unsigned long long);
extern void exit(int);
extern void free(void *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned char U;
typedef unsigned long long Hash;
enum {N=34, P=5, C=1<<P, K=3, L=1<<22};
typedef struct { U n; U a[N]; } Word;
typedef struct {Word w; U need;} Entry;
Entry *cache;
int p,full,pairs[C],pop[C];
Hash calls, expand, hit;
void init(void) {
    full=(1<<p)-1;
    for(int x=0;x<=full;x++) pop[x]=__builtin_popcount(x);
}
// Canonicalize the order of the columns of the incidence matrix.
// Split each class of identical columns so far into present / absent.
static inline void canon1(const Word *w, Word *v, int rev){
    int g[P]={full}; int cnt=1; int n=w->n;
    for(int i=0;i<n;i++){
        int x=w->a[rev?n-1-i:i],y=0,offset=0;
        int h[P],m=0;
        for(int j=0;j<cnt;j++){
            int a=g[j]&x,b=g[j]^a;
            if(a){h[m++]=a;y|=((1<<pop[a])-1)<<offset;}
            if(b)h[m++]=b;
            offset+=pop[g[j]];
        }
        for(int j=0;j<m;j++)g[j]=h[j];
        cnt=m;
        v->a[i]=y;
        if(cnt==p){
            int t[C];
            for(int j=0;j<p;j++)t[g[j]]=1<<j;
            while(++i<n){
                int s=w->a[rev?n-1-i:i],z=0;
                while(s){int b=s&-s;z|=t[b];s^=b;}
                v->a[i]=z;
            }
        }
    }
    v->n=n;
}
static inline Hash canon(const Word *w, Word *v){
    Word r;
    canon1(w,&r,0);canon1(w,v,1);
    if(__builtin_memcmp(r.a,v->a,r.n)<0)__builtin_memcpy(v->a,r.a,r.n);
    Hash h=0;
    for(int i=0;i<v->n;i++)h=(h*1000003)^v->a[i];
    return (h*11995408973635179863ULL)>>(64-22);
}
// Within a time interval the larger disks can make arbitrarily many moves.
// A neighboring superset can therefore take all moves of a subset.
static inline void push(Word *w, int x){
    if(pop[x]<2)return;
    int i=w->n;
    if(i&&(w->a[i-1]&x)==x)return;
    while(i&&(w->a[i-1]&x)==w->a[i-1])i--;
    if(i>=N){printf("word too long\n");exit(2);}
    w->a[i]=x;w->n=i+1;
}
int feasible(Word *w,int need);
// pre is the reduced word up to, but excluding, slot pos.
// x is the current peg of the smallest disk as a one-bit mask.
// Reuse slot i on descent: several moves can be in the same slot.
int gen(const Word *w,int need,Word *pre,int pos,int x,int r,int mask){
    Word v;
    if(r<=1){  // Exactly two or three moves.
        v=*pre;
        for(int i=pos;i<w->n;i++)push(&v,w->a[i]&~x);
        // For every edge used by this disk we need a moment when
        // it and all smaller disks are off both pegs. Future disks
        // do not constrain these moments.
        int seen=0;
        for(int j=0;j<v.n;j++)seen|=pairs[v.a[j]];
        if ((mask&~seen)==0 && feasible(&v,need-1))return 1;
    }
    if(r==0)return 0;
    v=*pre;
    for(int i=pos;i<w->n;i++){
        int s=w->a[i];push(&v,s&~x);
        if(s&x)for(int y=s^x;y;y&=y-1){
            int b=y&-y;
            if(gen(w,need,&v,i,b,r-1,mask|pairs[x|b]))return 1;
        }
    }
    return 0;
}
int feasible(Word *w,int need){
    calls++;
    if(need==0)return 1;
    if(!w->n)return 0;
    Word v;
    Hash h=canon(w,&v);
    Entry *e=cache+h;
    if(e->need && e->need<=need && e->w.n==v.n && !__builtin_memcmp(e->w.a,v.a,v.n)){hit++;return 0;}
    expand++;
    // Expand all starting pegs. Cache only fully excluded states.
    Word pre={0};
    for(int i=1;i<=full;i*=2)if(gen(&v,need,&pre,0,i,K,0))return 1;
    e->w=v;e->need=need;
    return 0;
}
int main(void) {
    // Test binom(p,3)+1 disks, with up to three additional slots each.
    const int target[6]={0,0,0,1,4,10};
    for(p=2;p<=5;p++){
        init();
        // A mask of pairs, distinct from the mask of pegs indexing it.
        for (int s=0;s<=full;s++){
            int a=0;
            pairs[s]=0;
            for(int j=1;j<=full;j++)if(pop[j]==2){
                if((s&j)==j) pairs[s]|=1<<a;
                a++;
            }
        }
        calls=expand=hit=0;
        cache=calloc(L,sizeof(Entry));
        if(!cache){printf("allocation failed\n");return 2;}
        Word w={1,{full}};
        if(feasible(&w,target[p]+1)){
            printf("Unexpected feasible case p=%d n=%d\n",p,target[p]+1);
            return 1;
        }
        printf("%d pegs: excluded %d disks; expanded %llu, cache %llu, calls %llu\n",
               p,target[p]+1,expand,hit,calls);
        fflush(0);
        free(cache);
    }
    return 0;
}
