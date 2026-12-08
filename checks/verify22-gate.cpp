// C++17. The input is the base corridor written by verify22.cjs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <functional>
#include <stdexcept>
#include <string>
#include <limits>
#include <vector>

using Code = std::uint64_t;
using Index = std::uint32_t;
using Byte = std::uint8_t;
using Masks = std::array<Index, 5>;
constexpr Byte unseen = 255;
constexpr Index chunkBase = 3125;

// The codes stay in the sorted checkpoint vector. Keeping only their indices
// in the lookup table avoids a separate heap allocation for each board.
size_t hashCode(Code key) {
    key=(key^(key>>30))*0xbf58476d1ce4e5b9ULL;
    key=(key^(key>>27))*0x94d049bb133111ebULL;
    return static_cast<size_t>(key^(key>>31));
}
struct StateIndex {
    static constexpr Index missing=std::numeric_limits<Index>::max();
    const std::vector<Code> &codes;
    std::vector<Index> table;
    explicit StateIndex(const std::vector<Code> &states) : codes(states) {
        size_t slots=16;
        while (slots-slots/4<states.size()) slots*=2;
        table.resize(slots,missing);
        for (Index i=0;i<states.size();++i) {
            size_t pos=hashCode(states[i]) & (slots-1);
            while (table[pos]!=missing) pos=(pos+1) & (slots-1);
            table[pos]=i;
        }
    }
    Index find(Code code) const {
        size_t pos=hashCode(code) & (table.size()-1);
        while(table[pos]!=missing && codes[table[pos]]!=code) pos=(pos+1) & (table.size()-1);
        return table[pos];
    }
};
struct JoinedStates {
    static constexpr Code empty=std::numeric_limits<Code>::max();
    std::vector<Code> table=std::vector<Code>(16,empty);
    size_t count=0;
    void insert(Code code) {
        const size_t mask=table.size()-1;
        size_t pos=hashCode(code)&mask;
        while(table[pos]!=empty) {
            if (table[pos]==code) return;
            pos=(pos+1)&mask;
        }
        table[pos]=code;
        if (++count>table.size()-table.size()/4) {
            auto old=std::move(table);
            table.assign(old.size()*2,empty);
            count=0;
            for (Code c:old) if(c!=empty) insert(c);
        }
    }
    void copyTo(std::vector<Code> &dest) const {
        dest.clear();
        dest.reserve(count);
        for (Code c:table) if(c!=empty) dest.push_back(c);
    }
};

struct Encoding {
    std::array<Masks, chunkBase> chunks{};
    std::array<Code, 128> weights{};
    std::array<Code, 24> powers{};

    Encoding() {
        powers[0] = 1;
        for (int i = 1; i < 24; ++i) powers[i] = 5 * powers[i-1];
        for (Index i = 0; i < chunkBase; ++i) {
            Index x = i;
            for (int d = 0; d < 5; ++d, x /= 5) chunks[i][x % 5] |= 1u << d;
        }
        for (Index i = 0; i < 128; ++i)
            for (int d = 0; d < 7; ++d)
                if (i & (1u << d)) weights[i] += powers[d];
    }

    Masks decode(Code id, int n) const {
        Masks m{};
        for (int shift = 0; shift < n; shift += 5, id /= chunkBase) {
            const auto &part = chunks[id % chunkBase];
            for (int p = 1; p < 5; ++p) m[p] |= part[p] << shift;
        }
        m[0] = ((1u << n) - 1) ^ m[1] ^ m[2] ^ m[3] ^ m[4];
        return m;
    }

    Code value(Index mask) const {
        return weights[mask & 127] + powers[7] * weights[(mask >> 7) & 127]
             + powers[14] * weights[(mask >> 14) & 127]
             + powers[21] * weights[(mask >> 21) & 127];
    }

    Code canonical(const Masks &m) const {
        auto ordered = m;
        std::sort(ordered.begin()+1, ordered.end(), std::greater<Index>());
        Code result = 0;
        for (int p = 1; p < 5; ++p) result += p * value(ordered[p]);
        return result;
    }
} encoding;

// Each edge is a move of a retained disk. The renaming carries the
// inserted disk to the same physical peg in the next representative.
struct Edge { Index to, data; };
struct PegInfo {
    std::array<Byte,5> top, representative;
    Byte occupied, largest, singletons;
};
// Once the two retained largest disks leave the source, the original path
// has only these many moves left. Deleting smaller disks preserves both caps.
struct EndWindow {
    int afterSecond, afterLargest, afterMerge, afterThird;
    bool permits(int stage,int distance) const {
        return stage==0 || (stage==1 && distance<=afterSecond)
                        || (stage==2 && distance<=afterLargest)
                        || (stage==3 && distance<=afterMerge);
    }
};
struct Graph {
    int n;
    bool thinFront, twoTargets, thinPair;
    const std::vector<Code> &codes;
    std::vector<Index> offsets;
    std::vector<Edge> edges;
    std::vector<PegInfo> info;
    std::vector<Byte> stages;
    std::vector<Byte> beforeThird;
    std::vector<Byte> largePile;
    Index start;

    Graph(const std::vector<Code> &states, int disks, bool thin, bool two,
          bool retainTwo=false, bool smallFinalPile=false)
        : n(disks), thinFront(thin), twoTargets(two), thinPair(smallFinalPile), codes(states) {
        if (codes.size()>std::numeric_limits<Index>::max()/5)
            throw std::runtime_error("lift would exceed the 32-bit vertex range");
        StateIndex index(codes);
        start=index.find(0);
        if (start==StateIndex::missing) throw std::runtime_error("missing source in checkpoint");
        if (retainTwo) {
            for (Code code:codes) {
                const auto pair=code/encoding.powers[n-2];
                const auto largest=pair/5, second=pair%5;
                const int stage=largest==0 ? (second==0 ? 0 : 1)
                                     : second==0 ? 4 : largest==second ? 3 : 2;
                stages.push_back(static_cast<Byte>(stage));
                if (thinPair) beforeThird.push_back(stage==0 && (code/encoding.powers[n-3])%5==0);
            }
        }
        offsets.reserve(codes.size()+1);
        info.reserve(codes.size());
        edges.reserve(codes.size()*5);
        for (Code code : codes) {
            offsets.push_back(static_cast<Index>(edges.size()));
            Masks m = encoding.decode(code,n);
            if (thinPair) {
                auto pile=m[1];
                Byte height=0;
                while (pile && height<4) {pile &= pile-1; ++height;}
                largePile.push_back(height);
            }
            PegInfo pegs{};
            Byte firstEmpty=5;
            for (Byte p=0; p<5; ++p) {
                Byte d=0;
                while (d<n && !(m[p] & (1u<<d))) ++d;
                pegs.top[p]=d;
                if (m[p] & (1u<<(n-1))) pegs.largest=p;
                if (m[p]) pegs.occupied |= 1u<<p;
                if (m[p] && !(m[p] & (m[p]-1))) pegs.singletons |= 1u<<p;
                if (p && !m[p]) firstEmpty=std::min(firstEmpty,p);
                pegs.representative[p] = p && !m[p] ? firstEmpty : p;
            }
            info.push_back(pegs);
            for (int a=0; a<5; ++a) for (int b=0; b<5; ++b) {
                const int disk=pegs.top[a];
                if (disk>=pegs.top[b]) continue;
                Index bit=1u<<disk;
                m[a]^=bit; m[b]^=bit;
                const auto dest=index.find(encoding.canonical(m));
                if (dest!=StateIndex::missing) {
                    Index rename=0;
                    for (int p=1; p<5; ++p) {
                        Index label=1;
                        for (int k=1; k<5; ++k) label += m[k]>m[p];
                        rename |= label<<(3*p);
                    }
                    Index blocked=(1u<<a)|(1u<<b);
                    if (edges.size()==std::numeric_limits<Index>::max())
                        throw std::runtime_error("checkpoint exceeds the 32-bit edge range");
                    edges.push_back({dest, rename | (blocked<<15) | (disk<<20)});
                }
                m[a]^=bit; m[b]^=bit;
            }
        }
        offsets.push_back(static_cast<Index>(edges.size()));
    }

    bool isAllowedGoal(int used, int singletons) const {
        if ((used & 1) || used==30) return false;
        if (twoTargets) {
            const int rest=used & (used-1);
            return !(rest & (rest-1));
        }
        if (!thinFront || singletons) return true;
        // At most two occupied pegs automatically leave the third empty.
        int afterOne=used & (used-1);
        return !(afterOne & (afterOne-1));
    }

    bool parentGoal(Index i) const {
        if (thinPair && (stages[i]!=3 || largePile[i]>3)) return false;
        return isAllowedGoal(info[i].occupied,info[i].singletons);
    }

    bool stageEdge(Index from,Index to,int disk,int direction) const {
        if (!direction) return true;
        if (stages[from]==4 || stages[to]==4) return false;
        if (thinPair && disk==n-3 && stages[from]==0 && stages[to]==0)
            return beforeThird[from]-beforeThird[to]==direction;
        return disk<n-2 || stages[to]-stages[from]==direction;
    }

    bool withinWindow(Index i,int distance,const EndWindow &window) const {
        return window.permits(stages[i],distance)
            && (!thinPair || beforeThird[i] || distance<=window.afterThird);
    }

    std::vector<Byte> goalDistances(const EndWindow *window=nullptr) const {
        std::vector<Byte> d(codes.size(),unseen);
        std::vector<Index> q;
        for (Index i=0; i<codes.size(); ++i)
            if (parentGoal(i)) {d[i]=0; q.push_back(i);}
        for (size_t k=0; k<q.size(); ++k) {
            Index i=q[k];
            for (Index e=offsets[i]; e<offsets[i+1]; ++e) {
                Index j=edges[e].to;
                if (d[j]!=unseen) continue;
                if (window && (!stageEdge(i,j,edges[e].data>>20,-1)
                              || !withinWindow(j,d[i]+1,*window))) continue;
                d[j]=d[i]+1; q.push_back(j);
            }
        }
        return d;
    }

    bool goal(Index i, int p) const {
        if (thinPair && (stages[i]!=3 || largePile[i]+(p==1)>3)) return false;
        const int bit=1<<p, old=info[i].occupied;
        const int singles=(old & bit) ? (info[i].singletons & ~bit) : (info[i].singletons | bit);
        return isAllowedGoal(old | bit,singles);
    }

    template<class Visit>
    void neighbors(Index id, int rank, bool freezeLargest, Visit visit, int direction=0) const {
        const Index i=id/5, p=id%5;
        const auto &pegs=info[i];
        if (pegs.top[p]>=rank) {
            for (Index b=0; b<5; ++b)
                if (pegs.top[b]>=rank && b!=p) visit(5*i+pegs.representative[b]);
        }
        for (Index e=offsets[i]; e<offsets[i+1]; ++e) {
            const auto edge=edges[e];
            const int disk=edge.data>>20;
            if (freezeLargest && disk==n-1) continue;
            if (!stageEdge(i,edge.to,disk,direction)) continue;
            if (disk>=rank && (edge.data & (1u<<(15+p)))) continue;
            visit(5*edge.to+((edge.data>>(3*p))&7));
        }
    }

    Code insert(Index id,int rank) const {
        Masks m=encoding.decode(codes[id/5],n);
        const Index low=(1u<<rank)-1;
        for (auto &mask:m) mask=(mask & low) | ((mask & ~low)<<1);
        m[id%5] |= 1u<<rank;
        return encoding.canonical(m);
    }
};

// An entire path survives in at least one lift (a single fixed deletion).
void lift(const Graph &g, const std::vector<Byte> &remaining, int rank, int budget,
          bool gate, JoinedStates &joined, std::vector<int> &bySuffix,
          const EndWindow *window=nullptr) {
    const size_t count=g.codes.size()*5;
    std::vector<Byte> forward(count,unseen), back(count,unseen);
    std::vector<Index> queue{5*g.start}, goals;
    forward[queue[0]]=0;
    for (size_t head=0; head<queue.size(); ++head) {
        Index x=queue[head];
        int d=forward[x];
        if (!gate && g.goal(x/5,x%5)) goals.push_back(x);
        if (d==budget) continue;
        g.neighbors(x,rank,gate,[&](Index y) {
            if (forward[y]!=unseen || d+1+remaining[y/5]>budget) return;
            forward[y]=static_cast<Byte>(d+1); queue.push_back(y);
        },window?1:0);
    }
    if (gate) {
        // After the central move the largest disk stays off the source.
        // Compute only the suffix lengths that could fit the budget.
        for (Index i=0; i<g.codes.size(); ++i) if (g.parentGoal(i)) {
            for (int p=1; p<5; ++p)
                if (g.info[i].representative[p]==p && g.goal(i,p)) goals.push_back(5*i+p);
        }
    }
    std::vector<Index> reverse=std::move(goals);
    for (Index x:reverse) back[x]=0;
    // e_5(20)=63 at n=21. The small control runs allow the full budget.
    int limit=gate && g.n==20 ? budget-64 : budget;
    if (gate && g.n==22) limit=budget-80; // e_5(22)=79 before the last disk moves.
    if (gate && g.n==23) limit=budget-88; // e_5(23)=87 for the 25-disk check.
    for (size_t head=0; head<reverse.size(); ++head) {
        Index x=reverse[head];
        int d=back[x];
        if (d==limit) continue;
        g.neighbors(x,rank,gate,[&](Index y) {
            if (back[y]!=unseen || (!gate && (forward[y]==unseen || forward[y]+d+1>budget))) return;
            if (window && !g.withinWindow(y/5,d+1,*window)) return;
            back[y]=static_cast<Byte>(d+1); reverse.push_back(y);
        },window?-1:0);
    }
    if (!gate) {
        for (Index x:reverse) joined.insert(g.insert(x,rank));
        return;
    }
    // Distances must meet across ONE legal largest-disk move. The
    // smaller disks are unchanged across that edge, including rank.
    for (Index x:queue) {
        Index i=x/5, p=x%5;
        if (p==0 || g.info[i].top[0]!=g.n-1) continue;
        for (Index e=g.offsets[i]; e<g.offsets[i+1]; ++e) {
            auto edge=g.edges[e];
            if (static_cast<int>(edge.data>>20)!=g.n-1 || (edge.data & (1u<<(15+p)))) continue;
            Index y=5*edge.to+((edge.data>>(3*p))&7);
            if (back[y]!=unseen) bySuffix[back[y]]=std::min(bySuffix[back[y]],int(forward[x]));
        }
    }
}

void saveParent(const std::string &path, const std::vector<Code> &states, int n, int budget) {
    if (std::ifstream(path,std::ios::binary)) throw std::runtime_error("output already exists");
    std::ofstream out(path,std::ios::binary);
    const std::array<Index,4> header{0x31473548u,Index(n),Index(budget),Index(states.size())};
    out.write(reinterpret_cast<const char*>(header.data()),16);
    out.write(reinterpret_cast<const char*>(states.data()),states.size()*8);
    if (!out) throw std::runtime_error("could not write parent corridor");
}

int main(int argc,char **argv) try {
    bool saveFront=argc==7 && std::string(argv[5])=="--save-front";
    bool check24=argc>=6 && std::string(argv[5])=="--check-24";
    bool check25=argc>=6 && std::string(argv[5])=="--check-25";
    bool thinPair=argc>=6 && std::string(argv[5])=="--thin-pair-26";
    bool doubleGate=thinPair || (argc>=6 && std::string(argv[5])=="--double-gate");
    if (argc!=5 && argc!=6 && !saveFront && !((check24 || check25 || doubleGate) && argc==7))
        throw std::runtime_error("usage: verify22-gate base.bin base_n final_n budget [parent-output.bin|--thin-front|--two-targets|--save-front output.bin|--check-24 [parent22.bin]|--check-25 [checkpoint-directory]|--double-gate [checkpoint-directory]|--thin-pair-26 [checkpoint-directory]]");
    int base=std::stoi(argv[2]), target=std::stoi(argv[3]), budget=std::stoi(argv[4]);
    bool thin=argc==6 && std::string(argv[5])=="--thin-front";
    bool two=argc==6 && std::string(argv[5])=="--two-targets";
    if (check24 && (target!=23 || budget!=86 || base<12 || base>22))
        throw std::runtime_error("--check-24 needs a base of 12..22 and target 23 at budget 86");
    if (check25 && (target!=24 || budget!=94 || base<12 || base>23))
        throw std::runtime_error("--check-25 needs a base of 12..23 and target 24 at budget 94");
    if (doubleGate && (target<23 || target>25))
        throw std::runtime_error("--double-gate supports 23..25 evacuation disks");
    if (thinPair && (target!=25 || (budget!=102 && budget!=103)))
        throw std::runtime_error("--thin-pair-26 checks 25 evacuation disks at budget 102 or runs the 103-move control");
    if (base<(doubleGate?10:two?8:thin?10:12) || base>=target || target>(doubleGate?25:check25?24:check24?23:22) || budget<1 || budget>=250)
        throw std::runtime_error("unsupported size or budget");
    // Independently certified evacuation distances for 21..24 small disks.
    const std::array<int,4> evacuation{71,79,87,95};
    EndWindow window{};
    if (doubleGate) {
        const int afterLarge=budget-1-evacuation[target-22];
        window={budget-1-evacuation[target-23],afterLarge,thinPair?2:afterLarge,
                thinPair?budget-1-evacuation[1]:budget};
    }
    auto corridorBudget = [&](int n) {
        if (doubleGate) {
            int allowance=budget;
            for (int m=target;m>n;--m) allowance-=m>=23?6:m>=20?5:4;
            return allowance;
        }
        if (check25) {
            // At 23 and 24 disks at least one disk moves six times.
            // The previous five- and four-move deletion bounds then apply.
            if (n>=22) return 82+6*(n-22);
            if (n>=19) return 67+5*(n-19);
            return 67-4*(19-n);
        }
        if (!check24) return budget-4*(target-n);
        // The per-disk evacuation caps give U_5(5)<=22 and U_5(4)=19.
        // Thus at 23 disks delete >=6 moves, at 20..22 delete >=5 moves.
        if (n==23) return 86;
        if (n>=19) return 65+5*(n-19);
        return 65-4*(19-n);
    };
    std::ifstream file(argv[1],std::ios::binary|std::ios::ate);
    if (!file || file.tellg()<16) throw std::runtime_error("invalid base file");
    auto length=static_cast<size_t>(file.tellg());
    file.seekg(0);
    std::array<Index,4> header{};
    file.read(reinterpret_cast<char*>(header.data()),16);
    if (header[0]!=0x31473548 || int(header[1])!=base || int(header[2])!=corridorBudget(base)
        || length!=16+size_t(8)*header[3]) throw std::runtime_error("base parameters do not match");
    std::vector<Code> tube(header[3]);
    if (!file.read(reinterpret_cast<char*>(tube.data()),tube.size()*8)) throw std::runtime_error("base read failed");
    for (int n=base+1;n<=target;++n) {
        int b=corridorBudget(n);
        bool gate=n==target && !thin && !two && !saveFront && !doubleGate;
        std::cout<<"n="<<n<<" budget="<<b<<" parent states="<<tube.size()<<std::endl;
        if (gate && argc==6 && !check24 && !check25) saveParent(argv[5],tube,n-1,b-4);
        if (gate && check24 && argc==7) saveParent(argv[6],tube,n-1,corridorBudget(n-1));
        if (tube.empty()) {
            if (n==target) {
                if (saveFront) saveParent(argv[6],tube,n,b);
                std::cout<<"within budget: NO"<<std::endl;
            }
            continue;
        }
        Graph g(tube,n-1,thin,two,doubleGate,thinPair);
        auto remaining=g.goalDistances(doubleGate?&window:nullptr);
        JoinedStates joined;
        std::vector<int> bySuffix(b+1,1000);
        for (int rank=0; rank<(thinPair?n-3:doubleGate?n-2:gate?n-1:n); ++rank)
            lift(g,remaining,rank,b,gate,joined,bySuffix,doubleGate?&window:nullptr);
        if (gate) {
            int best=1000;
            for (int q=0; q<=b; ++q) if (bySuffix[q]+1+q<=b) {
                std::cout<<"suffix="<<q<<" prefix="<<bySuffix[q]<<" total="<<(bySuffix[q]+1+q)<<'\n';
                best=std::min(best,bySuffix[q]+1+q);
            }
            std::cout<<"within budget: "<<(best<=b?"YES":"NO")<<std::endl;
        } else {
            joined.copyTo(tube);
            std::sort(tube.begin(),tube.end());
            if ((check25 || doubleGate) && argc==7) {
                const auto filename="corridor-"+std::to_string(n)+"-"+std::to_string(b)+".bin";
                saveParent((std::filesystem::path(argv[6])/filename).string(),tube,n,b);
                std::cout<<"saved "<<tube.size()<<" states for "<<n<<" disks"<<std::endl;
            }
            if (n==target) {
                if (saveFront) saveParent(argv[6],tube,n,b);
                std::cout<<(thin?"thin front states=":"front states=")<<tube.size()
                         <<"; within budget: "<<(tube.empty()?"NO":"YES")<<std::endl;
            }
        }
    }
} catch (const std::exception &e) { std::cerr<<e.what()<<'\n'; return 1; }
