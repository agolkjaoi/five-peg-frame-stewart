#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int n=argc>1?atoi(argv[1]):8,goal_limit=argc>2?atoi(argv[2]):1000000;
 int q=argc>3?atoi(argv[3]):3,first_target=5-q,mask_count=1<<q;
 vector<int> pw(n+1,1);for(int i=0;i<n;i++)pw[i+1]=pw[i]*5;
 vector<uint8_t> dist(pw[n],255);vector<int> queue;queue.reserve(pw[n]);queue.push_back(0);dist[0]=0;
 int best=1000;vector<int> goals;
 auto decode=[&](int s,int*top,int*pos){fill(top,top+5,n);for(int d=0;d<n;d++){int a=s%5;s/=5;pos[d]=a;if(top[a]==n)top[a]=d;}};
 for(size_t at=0;at<queue.size();at++){
  int s=queue[at];if(dist[s]>best)break;int top[5],pos[40];decode(s,top,pos);
  bool terminal=true;for(int a=0;a<first_target;a++)terminal&=top[a]==n;
  if(terminal){best=dist[s];goals.push_back(s);continue;}
  if(dist[s]>=best)continue;
  for(int a=0;a<5;a++)if(top[a]<n)for(int b=0;b<5;b++)if(top[a]<top[b]){int t=s+(b-a)*pw[top[a]];if(dist[t]==255){dist[t]=dist[s]+1;queue.push_back(t);}}
 }
 cout<<"n="<<n<<" q="<<q<<" optimum="<<best<<" states="<<queue.size()<<" goals="<<goals.size()<<"\n";
 int checked=0;bool fail=false;
 // Each endpoint is handled by reverse DP on the global shortest-path DAG.
 // masks[s] is a set (8-bit bitset) of achievable terminal impurity masks
 // along paths s -> the selected endpoint.  State impurity can be charged
 // whenever a disk is on a target different from its eventual target.
 for(int goal:goals){
  int gt[5],gp[40];decode(goal,gt,gp);bool all_used=true;for(int a=first_target;a<5;a++)all_used&=gt[a]!=n;if(!all_used)continue;
  // Symmetry: order final bottoms across target labels.
  int bottoms[5];fill(bottoms,bottoms+5,-1);for(int d=0;d<n;d++)bottoms[gp[d]]=d;
  bool sorted=true;for(int a=first_target;a<4;a++)sorted&=bottoms[a]<bottoms[a+1];if(!sorted)continue;
  checked++;if(checked>goal_limit)break;
  unordered_map<int,uint8_t> masks;vector<vector<int>> layer(best+1);masks[goal]=1;layer[best].push_back(goal);
  auto impurity=[&](const int* pos){int m=0;for(int d=0;d<n;d++)if(pos[d]>=first_target&&pos[d]!=gp[d])m|=1<<(pos[d]-first_target);return m;};
  auto join=[&](int bits,int extra){int out=0;for(int m=0;m<mask_count;m++)if(bits>>m&1)out|=1<<(m|extra);return out;};
  for(int t=best;t>0;t--)for(int s:layer[t]){
   int top[5],pos[40];decode(s,top,pos);
   for(int a=0;a<5;a++)if(top[a]<n)for(int b=0;b<5;b++)if(top[a]<top[b]){int d=top[a],v=s+(b-a)*pw[d];if(dist[v]+1!=dist[s])continue;pos[d]=b;int add=join(masks[s],impurity(pos));pos[d]=a;if(!masks.count(v)){masks[v]=0;layer[t-1].push_back(v);}masks[v]|=add;}
  }
  if(masks[0]&(1<<(mask_count-1))){
   fail=true;cout<<"COUNTEREXAMPLE endpoint="<<goal<<" checked="<<checked<<" masks="<<int(masks[0])<<"\n";
   int cur=0,already=0;
   while(cur!=goal){int top[5],pos[40];decode(cur,top,pos);bool got=false;for(int a=0;a<5&&!got;a++)if(top[a]<n)for(int b=0;b<5;b++)if(top[a]<top[b]){int d=top[a],v=cur+(b-a)*pw[d];if(dist[v]!=dist[cur]+1||!masks.count(v))continue;pos[d]=b;int extra=impurity(pos);pos[d]=a;int bits=masks[v];bool works=false;for(int m=0;m<mask_count;m++)if((bits>>m&1)&&((already|extra|m)==mask_count-1))works=true;if(works){cout<<d<<":"<<a<<"->"<<b<<" ";already|=extra;cur=v;got=true;break;}}assert(got);}cout<<"\n";break;
  }
 }
 cout<<"checked_symmetric_endpoints="<<checked<<" no_sink_counterexample="<<fail<<"\n";
}
