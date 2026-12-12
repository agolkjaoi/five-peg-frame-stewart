#include <bits/stdc++.h>
using namespace std;
long long four(int n) { int i=0;while((i+1)*(i+2)/2<=n)++i;return 1LL+(i-1+n-i*(i+1)/2)*(1LL<<i); }
int main(int argc,char**argv){int limit=argc>1?atoi(argv[1]):10;
 for(int n=2;n<=limit;++n)for(int h=1;h<n;++h){int m=n-h-1,c=m,total=1<<(2*n);vector<int16_t>dist(total,-1);vector<int>q;q.reserve(total);int goalbase=2<<(2*c);for(int d=c+1;d<n;++d)goalbase|=3<<(2*d);
 for(int code=0;code<(1<<m);++code){int st=goalbase;for(int d=0;d<m;++d)st|=(2+((code>>d)&1))<<(2*d);dist[st]=0;q.push_back(st);}
 int best=-1,bestst=-1;size_t head=0;
 while(head<q.size()) {int st=q[head++],D=dist[st];if(best>=0 && D>best)break;int top[4]={n,n,n,n};int z=st;for(int d=0;d<n;++d){int p=z&3;z>>=2;if(top[p]==n)top[p]=d;}
 if((st>>(2*m))==0 && top[0]==m){int occ=0;for(int p=1;p<4;++p)if(top[p]<m)++occ;if(occ<=2){best=D;bestst=st;break;}}
 for(int p=0;p<4;++p){int d=top[p];if(d==n)continue;for(int r=0;r<4;++r)if(p!=r && top[r]>d && !(d>c&&r==2)){int to=st+(r-p)*(1<<(2*d));if(dist[to]<0){dist[to]=D+1;q.push_back(to);}}}
 }
 long long bound=(four(n+1)+7)/4-1;
 long long refined=bound+(1LL<<(h-1))-1;
 if(best<refined){cerr<<"Refined bound failed at n="<<n<<" h="<<h<<"\n";return 1;}
 cout<<"n="<<n<<" m="<<m<<" h="<<h<<" suffix="<<best<<" gamma="<<bound<<" refined="<<refined<<" gap="<<(best-bound)<<" state="<<bestst<<" visited="<<q.size()<<"\n";
 }
}
