#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <numeric>
#include <queue>
#include <random>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
struct Edge { int v; uint8_t disk,from,to; };
struct Graph {
 int p,n,N; vector<int> pow; vector<vector<Edge>> adj;
 Graph(int p,int n):p(p),n(n),pow(n+1,1) {
  for(int d=0;d<n;d++)pow[d+1]=pow[d]*p; N=pow[n]; adj.resize(N);
  for(int u=0;u<N;u++) {
   vector<int> top(p,n); int s=u;
   for(int d=0;d<n;d++) {int a=s%p;s/=p;if(top[a]==n)top[a]=d;}
   for(int a=0;a<p;a++) if(top[a]<n) for(int b=0;b<p;b++) if(top[b]>top[a])
    adj[u].push_back({u+(b-a)*pow[top[a]],(uint8_t)top[a],(uint8_t)a,(uint8_t)b});
  }
 }
};
long long fs(const vector<int>& w,int p) {
 int n=w.size(); vector<vector<vector<long long>>> dp(p+1,vector<vector<long long>>(n+1,vector<long long>(n+1,(long long)1e15)));
 for(int k=2;k<=p;k++)for(int l=0;l<=n;l++){dp[k][l][l]=0;if(l<n)dp[k][l][l+1]=w[l];}
 for(int k=3;k<=p;k++)for(int len=2;len<=n;len++)for(int l=0;l+len<=n;l++){
  int r=l+len;for(int m=l;m<r;m++)dp[k][l][r]=min(dp[k][l][r],2*dp[k][l][m]+dp[k-1][m][r]);
 }
 return dp[p][0][n];
}
bool test(const Graph& g,const vector<int>& w,string kind) {
 const long long bound=fs(w,g.p),inf=1e15; int target=g.N-1;
 vector<long long> ds(g.N,inf); vector<int> parent(g.N,-1); vector<Edge> pe(g.N);
 priority_queue<pair<long long,int>, vector<pair<long long,int>>, greater<pair<long long,int>>> pq;
 pq.push({0,0}); ds[0]=0;
 while(!pq.empty()) {
  auto [du,u]=pq.top();pq.pop();if(ds[u]!=du)continue;if(du>=bound)return false;
  if(u==target){
   vector<Edge> path;for(int v=u;v;v=parent[v])path.push_back(pe[v]);reverse(path.begin(),path.end());
   cout<<"{\"p\":"<<g.p<<",\"n\":"<<g.n<<",\"kind\":\""<<kind<<"\",\"weights\":[";
   for(int i=0;i<g.n;i++){if(i)cout<<',';cout<<w[i];}cout<<"],\"fs\":"<<bound<<",\"true\":"<<du<<",\"moves\":[";
   vector<int> counts(g.n);for(int i=0;i<(int)path.size();i++){auto e=path[i];counts[e.disk]++;if(i)cout<<',';cout<<'['<<(int)e.disk<<','<<(int)e.from<<','<<(int)e.to<<']';}
   cout<<"],\"counts\":[";for(int i=0;i<g.n;i++){if(i)cout<<',';cout<<counts[i];}cout<<"]}"<<endl;return true;
  }
  for(auto e:g.adj[u])if(du+w[e.disk]<ds[e.v]){ds[e.v]=du+w[e.disk];parent[e.v]=u;pe[e.v]=e;pq.push({ds[e.v],e.v});}
 }
 return false;
}
int main(int argc,char**argv){int p=argc>1?atoi(argv[1]):4,n=argc>2?atoi(argv[2]):5,trials=argc>3?atoi(argv[3]):1000;Graph g(p,n);mt19937 rng(948103);int found=0;
 for(int it=0;it<trials;it++){vector<int>w(n);for(int&x:w)x=(int)(pow(2.,(rng()%800)/100.)+.5);string kind="random";int mode=argc>4?atoi(argv[4]):0;if(mode==1||(!mode&&it%3==1)){sort(w.begin(),w.end());kind="increasing";}if(mode==2||(!mode&&it%3==2)){sort(w.rbegin(),w.rend());kind="decreasing";}if(test(g,w,kind)){found++;if(found==6)break;}}
 cerr<<"p="<<p<<" n="<<n<<" trials="<<trials<<" found="<<found<<endl;
}
