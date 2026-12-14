/* Finite one-arm exclusions for the first six-peg replay price.
   Compile with -O3. No input files or external libraries.
   Peg 0 is private. Peg i (1 <= i <= 4) has the i-th exclusive threshold.
   The tests and the free-slot recursion are described in docs/en/six-price-zero.md. */
#ifdef _WIN32
extern int printf(const char *, ...);
extern int fflush(void *);
extern void *calloc(unsigned long long, unsigned long long);
extern void exit(int);
extern void free(void *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef unsigned char U;
typedef unsigned long long Hash;
enum { N=64, BITS=20, SIZE=1<<BITS };
typedef struct { int n; U a[N]; } Word;
typedef struct { Word w; int key, rem; } Entry;
typedef struct { int stage, starts, cap; } Shared;
typedef struct {
    const char *name;
    int owners, count, triples, num;
    Shared shared[3];
} Case;
static const Case *task;
static Entry *cache;
static int pop[32], starts[4], forced[4];
static Hash expanded;

/* Adjacent nested slots may be combined. */
static inline void push(Word *w,int x){
    if(pop[x]<2)return;
    int i=w->n;
    if(i && (w->a[i-1]&x)==x)return;
    while(i && (w->a[i-1]&x)==w->a[i-1])i--;
    if(i>=N)exit(3);
    w->a[i]=x;
    w->n=i+1;
}

/* Any partition with total capacity below the request excludes it.
   Four pegs use the independent 11-disk exclusion from free-slots.c.
   No bound on a five-peg block is needed. */
static int enough(const Word *w,int need){
    const int cap[]={0,0,1,4,10};
    int d[N+1]={0};
    for(int i=0;i<w->n;i++){
        int x=0,b=100;
        for(int j=i;j>=0;j--){
            x|=w->a[j];
            if(x==31)break;
            int t=d[j]+cap[pop[x]];
            if(t<b)b=t;
        }
        d[i+1]=b;
        if(b>=need)return 1;
    }
    return 0;
}

static int test(const Word *,int,int,int,int);

/* Insert the smallest remaining disk. Moves may reuse their slot.
   A shared disk never consumes the budget for three-move disks. */
static int place(const Word *w,int rem,int stage,int extra,int next,
                 const Word *pre,int pos,int peg,int k,int cap){
    if(k){
        Word v=*pre;
        for(int i=pos;i<w->n;i++)push(&v,w->a[i]&~peg);
        if(test(&v,rem,stage,extra-(k==3),next))return 1;
    }
    if(k==cap)return 0;
    Word v=*pre;
    for(int i=pos;i<w->n;i++){
        int a=w->a[i];
        push(&v,a&~peg);
        if(a&peg)for(int b=a^peg;b;b&=b-1)
            if(place(w,rem,stage,extra,next,&v,i,b&-b,k+1,cap))
                return 1;
    }
    return 0;
}

static int add(const Word *w,int rem,int stage,int extra,int next,int mask,int cap){
    Word empty={0};
    for(int k=mask;k;k&=k-1)
        if(place(w,rem,stage,extra,next,&empty,0,k&-k,0,cap))return 1;
    return 0;
}

/* rem counts exclusive disks, including any compulsory owners not yet
   chosen. stage is the number of thresholds already processed. */
static int test(const Word *w,int rem,int stage,int extra,int next){
    int left=task->num-next;
    if(rem<forced[stage])return 0;
    if(rem+left==0)return 1;
    if(!enough(w,rem+left))return 0;
    int key=16*stage+4*next+extra;
    Hash h=key;
    for(int i=0;i<w->n;i++)h=h*1000003+w->a[i];
    Entry *e=cache+((h*11995408973635179863ULL)>>(64-BITS));
    if(e->rem==rem && e->key==key && e->w.n==w->n &&
       !__builtin_memcmp(e->w.a,w->a,w->n))return 0;
    expanded++;
    /* 1. Next distinguished shared disk, in its assigned interval. */
    if(left && task->shared[next].stage==stage){
        Shared u=task->shared[next];
        if(add(w,rem,stage,extra,next+1,u.starts,u.cap))return 1;
    }
    /* 2. Cross the next threshold. A stationary opponent blocks
       that peg for every larger disk, at every time. */
    if(stage<3 && (!left || task->shared[next].stage>stage)){
        int peg=2<<stage;
        if(task->owners&peg){
            if(rem && add(w,rem-1,stage+1,extra,next,peg,2+(extra>0)))return 1;
        }else{
            Word v={0};
            for(int i=0;i<w->n;i++)push(&v,w->a[i]&~peg);
            if(test(&v,rem,stage+1,extra,next))return 1;
        }
    }
    /* 3. Another exclusive on a peg whose first disk was already
       chosen, on the private peg, or on peg 4 after three thresholds. */
    if(rem && add(w,rem-1,stage,extra,next,starts[stage],2+(extra>0)))return 1;
    e->w=*w;
    e->key=key;
    e->rem=rem;
    return 0;
}

static int feasible(const Case *t){
    task=t;
    for(int i=0;i<=3;i++){
        int past=(2<<i)-1;
        starts[i]=1|(t->owners&past)|(i==3?16:0);
        /* The third threshold may be absent. End before crossing it. */
        forced[i]=pop[t->owners&6&~past];
    }
    Word w={1,{31}};
    cache=calloc(SIZE,sizeof(Entry));
    if(!cache)exit(4);
    int res=test(&w,t->count,0,t->triples,0);
    free(cache);
    return res;
}

static int cases, failures;
static void exclude(Case t){
    if(feasible(&t)){
        failures++;
        printf("UNRESOLVED %s owners=%d n=%d starts=%d,%d,%d\n",
               t.name,t.owners,t.count,t.shared[0].starts,t.shared[1].starts,t.shared[2].starts);
        fflush(0);
    }
    cases++;
}

int main(void){
    for(int i=0;i<32;i++)pop[i]=__builtin_popcount(i);
    /* A positive case ensures that the transitions can produce a path.
       Move one disk on peg 1 to 0 while peg 2 is stationary. */
    if(!feasible(&(Case){"positive",2,1,0,0,{{0}}}))return 2;
    for(int j=4;j<=16;j*=2){
        for(int q=0;q<=1;q++){
            int a=q?j:2;
            for(int o=0;o<=1;o++){
                int right=o?12:4;
                exclude((Case){"P",right,13+o,1,2,{{0,a,1},{0,j,2}}});
                exclude((Case){"Q",right,13+o,3,2,{{0,a,1},{0,j,1}}});
            }
            exclude((Case){"T",12,13,1,3,{{0,a,1},{0,j,1},{0,j,2}}});
            exclude((Case){"B",4,12,1,3,{{0,a,1},{0,j,1},{1,28,2}}});
        }
        exclude((Case){"U",4,12,1,3,{{0,j,1},{0,j,1},{0,j,2}}});
        exclude((Case){"V",10,16,1,3,{{0,2,2},{0,j,2},{0,j,2}}});
    }
    exclude((Case){"S",10,17,0,2,{{1,4,1},{1,24,1}}});
    printf("Tested %d cases, %llu expansions\n",cases,expanded);
    return failures!=0;
}
