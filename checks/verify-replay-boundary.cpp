// c++ -std=c++17 -O3 checks/verify-replay-boundary.cpp -o boundary
// boundary q n lambda [raw|clip]   (small instances only)
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Board = string;                 // smallest disk first, labels '0'..'8'
struct Edge { int disk, to; };

static int K(int p, int t) {
    if (t == 1 || p < 2) return 0;
    if (p == 2) return t - 1;
    return 2 * K(p,t/2) + K(p-1,t) + p-1;
}

static Board canonical(Board x) {
    char image[10]{}, next = '0';
    for (char& c : x) {
        auto& target = image[c-'0'];
        if (!target) target = next++;
        c = target;
    }
    return x;
}

struct Values {
    vector<Board> boards;
    map<Board,int> ids;
    vector<int> power{1};
    vector<uint8_t> table;
    void list(int p, int n, Board x, int used) {
        if (int(x.size()) == n) {
            ids.emplace(x,int(boards.size()));
            boards.push_back(x);
            return;
        }
        for (int a=0; a<min(p,used+1); ++a)
            list(p,n,x+char('0'+a),max(used,a+1));
    }
    // A digit r>0 gives r moves before unit charges start.
    // Only the transition m -> m-1 pays a reward, of lambda-m.
    // For m=1 this is the ordinary starting-board value.
    void solve(int p, int n, int lambda, int m) {
        list(p,n,"",0);
        int N = int(boards.size());
        for (int i=0; i<n; ++i) {
            if (int64_t(N)*power.back()*(m+1)>450000000)
                throw runtime_error("state budget exceeded");
            power.push_back(power.back()*(m+1));
        }
        vector<vector<Edge>> adj(N);
        for (int x=0; x<N; ++x) {
            Board b = boards[x];
            int free = (1<<p)-1;
            for (int i=0; i<n; ++i) {
                int a = b[i]-'0';
                if (!(free & (1<<a))) continue;
                free ^= 1<<a;
                for (int j=0; j<p; ++j) if (free & (1<<j)) {
                    b[i] = char('0'+j);
                    adj[x].push_back({i,ids.at(canonical(b))});
                    b[i] = char('0'+a);
                }
            }
        }
        table.assign(N*power[n],0);
        vector<int> digit(n), todo;
        vector<bool> queued(N,false);
        for (int s=1; s<power[n]; ++s) {
            auto* values = table.data()+s*N;
            for (int i=0; i<n; ++i) digit[i]=s/power[i]%(m+1);
            todo.clear();
            for (int x=0; x<N; ++x) {
                int best=0;           // may stop immediately
                for (auto e : adj[x]) if (digit[e.disk]) {
                    int gain = digit[e.disk]==m ? lambda-m : 0;
                    best=max(best,gain+int(table[(s-power[e.disk])*N+e.to]));
                }
                values[x]=uint8_t(best);
                if (best) { todo.push_back(x); queued[x]=true; }
            }
            // Every legal edge is reversible, also in the peg quotient.
            for (size_t i=0; i<todo.size(); ++i) {
                int x=todo[i]; queued[x]=false;
                for (auto e : adj[x]) if (!digit[e.disk] && values[e.to]+1<values[x]) {
                    values[e.to]=uint8_t(values[x]-1);
                    if (!queued[e.to]) { todo.push_back(e.to); queued[e.to]=true; }
                }
            }
        }
    }
    int get(int id, int digits) const {
        return table[digits*boards.size()+id];
    }
};

int main(int argc, char** argv) try {
    if (argc!=5) throw runtime_error("usage: boundary q n lambda raw|clip");
    int p=stoi(argv[1]), n=stoi(argv[2]), lambda=stoi(argv[3]);
    string mode=argv[4];
    if (p<3 || p>9 || n<1 || n>10 || lambda<2 || lambda>32 ||
        (lambda&(lambda-1)) || n*(lambda-1)>255 ||
        (mode!="raw" && mode!="clip")) throw runtime_error("bad parameters");
    int m = mode=="raw" ? 1 : lambda/2;
    int limit = K(p,lambda)-K(p-1,lambda)-(mode=="clip" ? K(p,m) : 0);
    vector<Values> d(n+1);
    for (int i=0; i<=n; ++i) d[i].solve(p-1,i,lambda,1);
    Values q; q.solve(p,n,lambda,m);
    int best=-1, before=0, after=0;
    int64_t count=0;
    string witness;
    for (int x=0; x<int(q.boards.size()); ++x) {
        const auto& b=q.boards[x];
        for (int h=0; h<min(p,2+(*max_element(b.begin(),b.end())-'0')); ++h) {
            Board kept;
            vector<int> bits(n);
            for (int i=0; i<n; ++i) if (b[i]!='0'+h) {
                bits[i]=1<<kept.size();
                kept.push_back(b[i]);
            }
            auto& small=d[kept.size()];
            int y=small.ids.at(canonical(kept));
            for (int mask=0; mask<(1<<n); ++mask) {
                int s=0, t=0;
                for (int i=0; i<n; ++i) if ((mask>>i)&1) {
                    s+=m*q.power[i];
                    t+=bits[i];
                }
                int a=q.get(x,s), z=small.get(y,t);
                ++count;
                if (a-z>best) {
                    best=a-z; before=a; after=z;
                    witness=b+" h="+to_string(h)+" mask="+to_string(mask);
                }
            }
        }
    }
    cout<<mode<<" q="<<p<<" n="<<n<<" lambda="<<lambda<<" checks="<<count
        <<" max="<<best<<" bound="<<limit<<" board="<<witness
        <<" values="<<before<<","<<after<<"\n";
    return best>limit ? 1 : 0;
} catch (const exception& e) {
    cerr<<e.what()<<"\n";
    return 2;
}
