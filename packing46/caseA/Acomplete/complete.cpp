// Complete a Case A plain-row arrangement to a symmetric (46_7).
// C++17, e.g. g++ -O3 -std=c++17 complete.cpp -o complete
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
constexpr int H=20, N=38;
constexpr Mask bit(int x) {return Mask(1)<<x;}
constexpr Mask low = bit(H)-1, all = bit(N)-1;
constexpr Mask group(int i) {return i<4 ? Mask(31)<<(5*i) : Mask(63)<<(H+6*(i-4));}
inline int sizeOf(Mask m) {return __builtin_popcountll(m);}
inline int first(Mask m) {return __builtin_ctzll(m);}  // m != 0
inline int pop(Mask& m) {int x=first(m); m&=m-1; return x;}
static void require(bool p, const char *msg) {
    if (!p) throw std::runtime_error(msg);
}

struct Problem {
    Mask row[20], adj[N];
    int need[N];
    // Labels 0..19 are H lows, 20..37 V points.
    // The four heavy points are 38..41, tags 42..44, pivot 45.
    void load(const int *a) {
        Mask seen[N]={};
        for (int i=0; i<7; ++i) {
            for (Mask g=group(i); g;) {
                int x=pop(g); adj[x]=all^group(i);
            }
        }
        for (int r=0; r<20; ++r) {
            Mask m=0;
            for (int j=0; j<4; ++j) if (j!=r/5) {
                int y=*a++; require(y<5,"H index outside 0..4");
                m|=bit(5*j+y);
            }
            for (int j=0; j<3; ++j) {
                int y=*a++; require(y<6,"V index outside 0..5");
                m|=bit(H+6*j+y);
            }
            row[r]=m;
            for (Mask z=m; z;) {
                int x=pop(z);
                require(!(seen[x]&bit(r/5)),"two plain rows share a heavy and another point");
                seen[x]|=bit(r/5);
                require((adj[x]&m)==(m^bit(x)),"a pair occurs twice in plain rows");
                adj[x]^=m^bit(x);
            }
        }
        for (int x=0; x<N; ++x) {
            need[x]=6-sizeOf(seen[x]); // also on a pivot line
            require(need[x]==3 || (x>=H && need[x]==2),"impossible plain point degree");
        }
    }

    // Enumerate cliques in strictly increasing order. Returning true from
    // the visitor signals that the caller has already found enough cliques.
    template<int k, class F> bool enumerate(Mask pool, Mask prefix, F& visit) const {
        while (sizeOf(pool)>=k) {
            int v=pop(pool);
            if constexpr (k==1) {
                if (visit(prefix|bit(v))) return true;
            } else {
                if (enumerate<k-1>(pool&adj[v],prefix|bit(v),visit)) return true;
            }
        }
        return false;
    }
    // Every point of plain degree four needs two more rows besides its
    // pivot line. Those rows must have no other point in common.
    bool pairsPossible() const {
        // There are two neighbors per group in six groups. Thus there are
        // at most 6*2^5 five-cliques. The code uses a dynamic vector anyway.
        std::vector<Mask> found;
        for (int v=H; v<N; ++v) if (need[v]==2) {
            found.clear();
            auto visit=[&](Mask m) {
                for (Mask n:found) if (!(m&n)) return true;
                found.push_back(m);
                return false;
            };
            if (!enumerate<5>(adj[v],0,visit)) return false;
        }
        return true;
    }

    std::vector<Mask> candidates;
    std::vector<int> containing[N];
    Mask usedPairs[N]; // union of selected rows containing each point
    int chosen[3][6];
    std::uint64_t nodes=0;
    void prepare() {
        candidates.clear();
        for (int x=0; x<N; ++x) {
            containing[x].clear();
            usedPairs[x]=0;
        }
        auto add=[&](Mask m) {
            for (Mask z=m; z;) containing[pop(z)].push_back(int(candidates.size()));
            candidates.push_back(m);
            return false;
        };
        enumerate<6>(all,0,add);
    }
    bool fits(Mask m) const {
        for (Mask z=m; z;) {
            int x=pop(z);
            if (!need[x] || ((m^bit(x))&usedPairs[x])) return false;
        }
        return true;
    }
    // Use one tag at a time. Begin each family with its unique row covering
    // low 0 and order the three tags by that row's candidate number.
    bool complete(int tag=0, int depth=0, Mask used=0) {
        ++nodes;
        if (depth==6) {
            for (int x=0; x<N; ++x) if (need[x]>2-tag) return false;
            return tag==2 || complete(tag+1);
        }
        int uncovered=sizeOf(low&~used), left=6-depth;
        if (uncovered<3*left || uncovered>4*left) return false;
        int x=first(low&~used);
        for (int c:containing[x]) {
            if (depth==0 && tag>0 && c<=chosen[tag-1][0]) continue;
            Mask m=candidates[c];
            if (m&used || !fits(m)) continue;
            chosen[tag][depth]=c;
            for (Mask z=m; z;) {
                int y=pop(z); --need[y]; usedPairs[y]|=m^bit(y);
            }
            if (complete(tag,depth+1,used|m)) return true;
            for (Mask z=m; z;) {
                int y=pop(z); ++need[y]; usedPairs[y]^=m^bit(y);
            }
        }
        return false;
    }
    void printChecked(std::size_t index) const {
        std::vector<Mask> blocks;
        for (int i=0; i<7; ++i)
            blocks.push_back(bit(45)|group(i)|(i<4 ? bit(38+i) : 0));
        blocks.push_back(bit(45)-bit(38));  // all heavies and tags
        for (int r=0; r<20; ++r) blocks.push_back(bit(38+r/5)|row[r]);
        for (int t=0; t<3; ++t)
            for (int c:chosen[t]) blocks.push_back(bit(42+t)|candidates[c]);
        require(blocks.size()==46,"bad witness size");
        int degrees[46]={};
        for (int j=0; j<46; ++j) {
            require(sizeOf(blocks[j])==7,"bad witness block");
            for (int i=0; i<j; ++i)
                require(sizeOf(blocks[i]&blocks[j])<=1,"bad witness overlap");
            for (Mask z=blocks[j]; z;) ++degrees[pop(z)];
        }
        for (int d:degrees) require(d==7,"bad witness replication");
        std::cout << "witness for instance " << index << '\n';
        for (Mask z:blocks) {
            while (z) std::cout << pop(z) << ' ';
            std::cout << '\n';
        }
    }
};

int main(int argc,char** argv) {
    std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
    bool fast=true;
    if (argc==2 && std::string(argv[1])=="--full") fast=false;
    else if (argc!=1) {
        std::cerr << "usage: complete [--full] < instances.txt\n"; return 2;
    }
    std::string line;
    Problem p;
    std::size_t lineNo=0, n=0, filter=0, rejected=0, witness=0;
    try {
        while (std::getline(std::cin,line)) {
            ++lineNo;
            require(line.find(char(0))==std::string::npos,"embedded null character");
            int a[120], count=0;
            for (const char *s=line.c_str(); *s; ++s) {
                if (*s==' ' || *s=='\t' || *s=='\r') continue;
                require(*s>='0' && *s<='5' && count<120,"expected 120 indices");
                a[count++]=*s-'0';
                char c=s[1];
                require(!c || c==' ' || c=='\t' || c=='\r',"expected a separator");
            }
            if (!count) continue;
            require(count==120,"expected 120 indices");
            p.load(a); ++n;
            if (fast && !p.pairsPossible()) { ++filter; continue; }
            p.prepare();
            if (!p.complete()) { ++rejected; continue; }
            ++witness;
            p.printChecked(n);
        }
        require(std::cin.eof() && !std::cin.bad(),"input failure");
        require(n!=0,"no instances");
    } catch (const std::exception& e) {
        std::cerr << "input line " << lineNo << ": " << e.what() << '\n'; return 2;
    }
    std::cout << "instances " << n << "\nrejected_by_degree_four " << filter
              << "\nrejected_by_full_search " << rejected << "\nsearch_nodes " << p.nodes
              << "\nextendible " << witness << '\n';
    return witness ? 1 : 0;
}
