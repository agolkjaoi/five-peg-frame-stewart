#include <bits/stdc++.h>
using namespace std;
// Fixed P=4, initial A=0, unused final X=1, other goals C=2,D=3.
// Disks 0..r-1 are small; r-1 freezes at first P arrival, all larger
// avoid P. Both C and D must end with a large disk. State also keeps
// minimum number of small disks outside P along the whole path.
int main(int argc,char**argv){
 int r=argc>1?atoi(argv[1]):5,k=argc>2?atoi(argv[2]):2,n=r+k;
 vector<int> pw(n+1,1);for(int i=0;i<n;i++)pw[i+1]=pw[i]*5;
 vector<vector<int>> F(6,vector<int>(n+2,1000000));for(int p=2;p<=5;p++){F[p][0]=0;F[p][1]=1;}
 for(int i=1;i<=n+1;i++)F[3][i]=(1<<i)-1;
 for(int p=4;p<=5;p++)for(int i=2;i<=n+1;i++)for(int j=0;j<i;j++)F[p][i]=min(F[p][i],2*F[p][j]+F[p-1][i-j]);
 vector<int> rhs(r+1);int cap=0;for(int j=0;j<=r;j++){rhs[j]=F[5][r-j]+(F[4][k+j+1]-1)/2;cap=max(cap,rhs[j]);}
 int layers=r+1;vector<uint8_t> dist((size_t)pw[n]*layers,255);
 vector<uint32_t> queue;queue.reserve(min<size_t>(dist.size(),10000000));
 uint32_t start=r;queue.push_back(start);dist[start]=0;
 vector<int> best(r+1,1000000);vector<uint32_t> goal(r+1,UINT_MAX);
 for(size_t head=0;head<queue.size();head++){
  uint32_t stj=queue[head];int st=stj/layers,low=stj%layers,distance=dist[stj],u=st;
  int top[5];fill(top,top+5,n);int outside=0,bpeg=-1,mask=0,bigmask=0;
  for(int d=0;d<n;d++){int a=u%5;u/=5;mask|=1<<a;if(top[a]==n)top[a]=d;if(d<r)outside+=(a!=4);else bigmask|=1<<a;if(d==r-1)bpeg=a;}
  if(!(mask&3)&&bpeg==4&&bigmask==12){if(best[low]>distance){best[low]=distance;goal[low]=stj;}}
  if(distance>=cap-1)continue;
  for(int a=0;a<5;a++)if(top[a]<n&&!(top[a]==r-1&&a==4))for(int b=0;b<5;b++)if(top[a]<top[b]&&!(top[a]>=r&&b==4)){
   int d=top[a],nextout=outside+(d<r?int(a==4)-int(b==4):0),nextlow=min(low,nextout);
   uint32_t nxt=(st+(b-a)*pw[d])*layers+nextlow;if(dist[nxt]==255){dist[nxt]=distance+1;queue.push_back(nxt);}
  }
 }
 cout<<"r="<<r<<" k="<<k<<" explored="<<queue.size()<<" cap="<<cap<<"\n";
 int failures=0;
 for(int j=0;j<r;j++){cout<<" j="<<j<<" best="<<best[j]<<" rhs="<<rhs[j]<<"\n";if(best[j]>=rhs[j])continue;failures++;
  // Backtrack through directed predecessors, allowing the previous low
  // to be larger when this vertex establishes a new outside minimum.
  vector<array<int,3>> moves;uint32_t cur=goal[j];
  while(dist[cur]){
   int st=cur/layers,low=cur%layers,u=st;int top[5],pos[32];fill(top,top+5,n);int outside=0;
   for(int d=0;d<n;d++){int a=u%5;u/=5;pos[d]=a;if(top[a]==n)top[a]=d;if(d<r)outside+=(a!=4);}
   bool found=false;
   for(int a=0;a<5&&!found;a++)if(top[a]<n)for(int b=0;b<5&&!found;b++)if(top[a]<top[b]){
    int d=top[a]; // reverse physical a -> b, forward b -> a
    if((d==r-1&&b==4)||(d>=r&&b==4))continue;
    int pst=st+(b-a)*pw[d];int pout=outside+(d<r?int(a==4)-int(b==4):0);
    for(int plow=low;plow<=min(r,pout);plow++)if(min(plow,outside)==low){uint32_t prev=pst*layers+plow;if(dist[prev]+1==dist[cur]){moves.push_back({d,b,a});cur=prev;found=true;break;}}
   }
   assert(found);
  }
  reverse(moves.begin(),moves.end());cout<<" COUNTEREXAMPLE minoutside="<<j<<" length="<<moves.size()<<"\n";for(auto [d,a,b]:moves)cout<<d<<":"<<a<<"->"<<b<<" ";cout<<"\n";
 }
 cout<<" failures="<<failures<<"\n";
}
