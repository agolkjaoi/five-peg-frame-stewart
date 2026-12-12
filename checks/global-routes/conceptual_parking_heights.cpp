#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int p=argc>1?atoi(argv[1]):5,n=argc>2?atoi(argv[2]):8;
 vector<int> pw(n+1,1); for(int i=0;i<n;i++)pw[i+1]=pw[i]*p;
 vector<vector<int>> F(p+1,vector<int>(n+1,100000000));
 for(int q=2;q<=p;q++){F[q][0]=0;F[q][1]=1;}
 for(int i=1;i<=n;i++) F[3][i]=(1<<i)-1;
 for(int q=4;q<=p;q++)for(int i=2;i<=n;i++)for(int j=0;j<i;j++)F[q][i]=min(F[q][i],2*F[q][j]+F[q-1][i-j]);
 vector<int16_t> dist(pw[n],-1); vector<int> queue; queue.reserve(pw[n]);queue.push_back(0);dist[0]=0;
 map<vector<int>,pair<int,int>> shapes;
 for(size_t it=0;it<queue.size();it++){
  int st=queue[it],u=st; int top[8],heights[8];fill(top,top+p,n);fill(heights,heights+p,0);
  for(int d=0;d<n;d++){int a=u%p;u/=p;if(top[a]==n)top[a]=d;heights[a]++;}
  if(!heights[0]&&!heights[1]){vector<int> h(heights+2,heights+p);sort(h.begin(),h.end());if(!shapes.count(h)||shapes[h].first>dist[st])shapes[h]={dist[st],st};}
  for(int a=0;a<p;a++)if(top[a]<n)for(int b=0;b<p;b++)if(top[b]>top[a]){int v=st+(b-a)*pw[top[a]];if(dist[v]<0){dist[v]=dist[st]+1;queue.push_back(v);}}
 }
 cout<<"p="<<p<<" n="<<n<<" states="<<queue.size()<<" shapes="<<shapes.size()<<"\n";
 int count=0;
 for(auto [h,best]:shapes){int canonical=INT_MAX;auto hh=h;do{int c=0;for(int i=0;i<p-2;i++)c+=F[p-i][hh[i]];canonical=min(canonical,c);}while(next_permutation(hh.begin(),hh.end()));
  if(best.first<canonical){count++;cout<<"FAIL shape";for(int x:h)cout<<" "<<x;cout<<" actual="<<best.first<<" canonical="<<canonical<<" state="<<best.second<<"\n";
   int st=best.second;vector<array<int,3>> moves;while(dist[st]>0){int u=st;int top[8];fill(top,top+p,n);for(int d=0;d<n;d++){int a=u%p;u/=p;if(top[a]==n)top[a]=d;}bool got=false;for(int a=0;a<p&&!got;a++)if(top[a]<n)for(int b=0;b<p;b++)if(top[b]>top[a]){int v=st+(b-a)*pw[top[a]];if(dist[v]==dist[st]-1){moves.push_back({top[a],b,a});st=v;got=true;break;}}assert(got);}
   reverse(moves.begin(),moves.end());for(auto [d,a,b]:moves)cout<<d<<":"<<a<<"->"<<b<<" ";cout<<"\n";
  }
 }
 cout<<"failures="<<count<<"\n";
}
