/* Optional generator of slot certificates. Its output is untrusted.
   The Lean checker re-examines every peg, split and candidate. */
#define FREE_SLOTS_COVER
#include "free-slots.c"

int perm[120][32],permct;
void perms(int k,int used,int *a){
 if(k==p){
  int *s=perm[permct++];
  for(int i=0;i<=full;i++){s[i]=0;for(int x=i;x;x&=x-1)s[i]|=a[__builtin_ctz(x)];}
  return;
 }
 for(int i=1;i<=full;i*=2)if(!(used&i)){a[k]=i;perms(k+1,used+i,a);}
}

// A necessary test is that the ordered subsequence of masks of the
// maximum size can be embedded, after consecutive repeats are collapsed.
typedef struct {
 Word w;
 int width, runs[6];
 unsigned poss[32];
} Rep;
Rep reps[2][10000];int ct[2],layer;
static void rep(Rep *r, const Word *v){
 *r=(Rep){.w=*v};
 if(v->n>31)exit(5);
 int last[6]={0};
 for(int i=0;i<v->n;i++){
  int m=v->a[i],k=pop[m];
  if(k>r->width)r->width=k;
  if(last[k]!=m){last[k]=m;r->runs[k]++;}
  for(int s=m;s;s=(s-1)&m)r->poss[s]|=1u<<i;
 }
}
static int dominates(const Rep *a,const Rep *b){
 if(a->width>b->width || (a->width==b->width && a->runs[a->width]>b->runs[a->width]))return 0;
 int n=a->w.n;
 for(int k=0;k<permct;k++){
  int *pm=perm[k];
  unsigned x=~0u;
  for(int i=0;i<n&&x;i++){
   x&=b->poss[pm[a->w.a[i]]]; x|=-x;
  }
  if(x)return k*2+2;
  x=~0u;
  for(int i=n-1;i>=0&&x;i--){
   x&=b->poss[pm[a->w.a[i]]]; x|=-x;
  }
  if(x)return k*2+1;
 }
 return 0;
}
// The first pass builds a maximal list. The second pass collects the
// particular embeddings useful to each parent. Hints can be redundant.
int collecting,used[1000000],num,witness[L];
int hint(Word *w,int need){
 Hash hash=0;
 for(int i=0;i<w->n;i++)hash=hash*1000003+w->a[i];
 int key=(hash*11995408973635179863ULL)>>(64-22);
 Entry *e=cache+key;
 int code=0;
 if(e->need==need && e->w.n==w->n && !__builtin_memcmp(e->w.a,w->a,w->n))
    code=witness[key];
 if(!code){
  Rep r;rep(&r,w);
  for(int i=0;i<ct[layer];i++){
   int ans=dominates(&r,&reps[layer][i]);
   if(!ans)continue;
   // Lean accumulates the child slots in reverse. The high bit in
   // the low halfword requests time reversal of the target.
   int k=(ans-1)/2;
   code=i*65536+((ans%2==0)?32768:0);
   for(int j=0;j<P;j++){
    int dest=j<p?__builtin_ctz(perm[k][1<<j]):j;
    code+=dest<<(3*j);
   }
   break;
  }
  if(!code)exit(7);
  e->w=*w;e->need=need;witness[key]=code;
 }
 for(int i=0;i<num;i++)if(code==used[i])return 0;
 if(num>=1000000)exit(8);
 used[num++]=code;
 return 0;
}
int feasible(Word *w,int need){
 calls++;
 if(!need){printf("refute\n");exit(1);}
 if(!ub(w,need)){pruned++;return 0;}
 if(collecting)return hint(w,need);
 Word v; Hash h=canon(w,&v);
 Entry *e=cache+h;
 if(e->need==need && e->w.n==v.n && !__builtin_memcmp(e->w.a,v.a,v.n)){hit++;return 0;}
 e->w=v;e->need=need;
 expand++;
 Rep r;rep(&r,&v);
 int j=0;
 for(;j<ct[layer];j++)if(dominates(&r,&reps[layer][j]))return 0;
 for(j=0;j<ct[layer];)if(dominates(&reps[layer][j],&r))reps[layer][j]=reps[layer][--ct[layer]];else j++;
 if(ct[layer]>=10000)exit(6);
 reps[layer][ct[layer]++]=r;
 return 0;
}
int main(void){
 int t[6]={0,0,1,4,10,20};
 for(p=2;p<=5;p++){
  init();permct=0;int a[5];perms(0,0,a);
  cache=calloc(L,sizeof(Entry));if(!cache)exit(2);
  ct[0]=1;rep(&reps[0][0],&(Word){1,{full}});layer=1;
  for(int n=t[p]+1;n>0&&ct[!layer];n--){
   ct[layer]=0;expand=calls=pruned=hit=0;
   for(int x=0;x<ct[!layer];x++){
    Word pre={0};
    for(int i=1;i<=full;i*=2)gen(&reps[!layer][x].w,n,&pre,0,i,K);
   }
   free(cache);cache=calloc(L,sizeof(Entry));if(!cache)exit(2);
   collecting=1;
   printf("%d %d %d\n",p,n-1,ct[!layer]);
   for(int x=0;x<ct[!layer];x++){
    Word *w=&reps[!layer][x].w;
    num=0;
    Word pre={0};
    for(int i=1;i<=full;i*=2)gen(w,n,&pre,0,i,K);
    for(int i=0;i<w->n;i++)printf("%d ",(int)w->a[i]);
    printf(":");
    for(int i=0;i<num;i++)printf(" %d",used[i]);
    printf("\n");
   }
   fflush(0);
   collecting=0;
   free(cache);cache=calloc(L,sizeof(Entry));if(!cache)exit(2);
   layer=!layer;
  }
  cap[p]=t[p];free(cache);
 }
}
