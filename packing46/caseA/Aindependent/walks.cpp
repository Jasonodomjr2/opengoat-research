// Compute the Case A core classes via 6-cycles in the S5 derangement graph.
// g++ -O3 -std=c++17 walks.cpp -o walks && ./walks > cores.txt
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using namespace std;
using P = array<int,5>;
using G = array<int,4>;
using Word = array<int,5>;
using Matrix = array<array<int,4>,4>;
using ll = long long;
constexpr int N = 120;
P perm[N];
int mult[N][N], inv[N], conjugated[N][N];
bool adj[N][N];
vector<int> nb[N], best[N];
vector<G> groups;
map<Word,int> histogram;
ll raw = 0, inner = 0;

int idx(P p) {
    int i = lower_bound(perm,perm+N,p)-perm;
    assert(i<N && perm[i]==p);
    return i;
}

void prepare() {
    G g = {0,1,2,3};
    do { groups.push_back(g); } while (next_permutation(g.begin(),g.end()));
    P p = {0,1,2,3,4};
    int n = 0;
    do { perm[n++]=p; } while (next_permutation(p.begin(),p.end()));
    assert(n==N && groups.size()==24);
    for(int a=0; a<N; ++a) {
        for(int b=0; b<N; ++b) {
            P c;
            bool ok = true;
            for(int i=0; i<5; ++i) {
                c[i] = perm[a][perm[b][i]];
                if(perm[a][i]==perm[b][i]) ok = false;
            }
            mult[a][b] = idx(c);
            if (mult[a][b]==0) inv[a] = b;
            adj[a][b] = ok;
            if (ok) nb[a].push_back(b);
        }
        assert(nb[a].size()==44);
    }
    for(int x=0; x<N; ++x) {
        int smallest = N;
        for(int i=0; i<N; ++i) {
            int y = mult[inv[i]][mult[x][i]];
            conjugated[i][x] = y;
            if (y<smallest) { best[x].clear(); smallest=y; }
            if (y==smallest) best[x].push_back(i);
        }
    }
}

ll closed_walks() {
    // Independent check of the raw number of length-six walks at identity.
    array<ll,N> v{};
    v[0]=1;
    for(int t=0;t<6;++t) {
        array<ll,N> w{};
        for(int i=0;i<N;++i) for(int j:nb[i]) w[j]+=v[i];
        v=w;
    }
    return v[0];
}

Word normalize(const Matrix &m,const G &g) {
    // Labels of newly numbered rows/columns expressed in old coordinates.
    auto edge = [&](int i, int j) {return m[g[i]][g[j]];};
    int row[4]={0}, col[4];
    for(int j=1;j<=3;++j) col[j]=edge(0,j);
    for(int i=1;i<=3;++i) {
        int j=(i%3)+1;
        row[i]=mult[inv[edge(i,j)]][col[j]];
    }
    col[0]=mult[edge(1,0)][row[1]];
    auto f = [&](int i,int j) {return mult[inv[col[j]]][mult[edge(i,j)][row[i]]];};
    assert(f(0,1)==0 && f(0,2)==0 && f(0,3)==0 && f(1,2)==0 &&
           f(2,3)==0 && f(3,1)==0 && f(1,0)==0);
    return Word{f(1,3), f(2,1), f(3,2), f(2,0), f(3,0)};
}

Word canonical(const Word &s) {
    Matrix m{}; // Entries 01,02,03,10,20,30,12 are identity. Diagonal ignored.
    m[1][3]=s[0]; m[2][3]=s[1]; m[2][1]=s[2]; m[3][1]=s[3]; m[3][2]=s[4];
    Word ans;
    ans.fill(N);
    for (const G &g:groups) {
        Word u = normalize(m,g);
        for(int i:best[u[0]]) {
            Word z;
            for(int k=0;k<5;++k) z[k]=conjugated[i][u[k]];
            ans=min(ans,z);
        }
    }
    return ans;
}

void walk(int len, Word &s, const vector<int> &stab) {
    if(len==5) {
        ++inner;
        assert(N%stab.size()==0);
        int w=N/stab.size();
        raw+=w;
        histogram[canonical(s)]+=w;
        return;
    }
    for(int p:nb[len ? s[len-1] : 0]) {
        if(len==4 && !adj[p][0]) continue;
        // Lex leader under simultaneous conjugation, prefix by prefix.
        bool minimal = true;
        vector<int> next;
        for (int i:stab) {
            if(conjugated[i][p]<p) {minimal=false; break;}
            if(conjugated[i][p]==p) next.push_back(i);
        }
        if(!minimal) continue;
        assert(!next.empty());
        s[len]=p;
        walk(len+1,s,next);
    }
}

int main() {
    prepare();
    vector<int> all(N);
    iota(all.begin(),all.end(),0);
    Word s{};
    walk(0,s,all);
    ll target=closed_walks();
    assert(raw==target);
    cerr << "closed walks at identity " << target << "\n"
         << "weighted enumeration " << raw << "\n"
         << "classes before permuting groups " << inner << "\n"
         << "classes after permuting groups " << histogram.size() << "\n";
    map<int,int> aut;
    for(auto &kv:histogram) {
        assert((24*N)%kv.second==0);
        ++aut[24*N/kv.second];
        for(int p:kv.first) for(int x:perm[p]) cout<<x;
        cout<<'\n';
    }
    for(auto &kv:aut)
        cerr<<"stabilizer order "<<kv.first<<" classes "<<kv.second<<"\n";
}
