/*
 Case B core audit by partial Latin squares. Labels 0..4 denote
 anchors. 5 denotes a missing anchor and is fixed by all permutations.
 Build with GNU C++17. Keep assertions enabled.
*/
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
using U = uint64_t;
using P = array<int,6>;
using Row = array<int,3>;
using Core = array<Row,21>;
using Key = pair<U, U>;
using Axis = array<int,3>;
struct Sym { int a,b; };
struct Proj {
    U rep;
    vector<Sym> maps;
};
constexpr U bit(int i,int j){return U(1)<<(6*i+j);}
const int G=120;
const int fullGroup=6*G*G*G;
P perm[G];
int invp[G];
unordered_map<U,Proj> norms;
map<U,int> orbitSize;
vector<P> degrees;
vector<Axis> axes;

U transform(U g,int i,int j){
    U h=0;
    while(g){
        int k=__builtin_ctzll(g);
        h |= bit(perm[i][k/6],perm[j][k%6]);
        g&=g-1;
    }
    return h;
}
void registerGraph(U g){
    if(norms.count(g))return;
    U canonical=g;
    for(int i=0;i<G;i++)for(int j=0;j<G;j++)
        canonical=min(canonical,transform(g,i,j));
    for(int i=0;i<G;i++)for(int j=0;j<G;j++){
        U m=transform(canonical,i,j);
        auto &pr=norms[m];
        if(pr.maps.empty()) orbitSize[canonical]++;
        pr.rep=canonical;
        pr.maps.push_back({invp[i],invp[j]});
    }
}
int graphCount=0;
void supports(int i,const P& d,P &c,U g){
    if(i==6){
        assert(c==P{});
        graphCount++;
        registerGraph(g);
        return;
    }
    // Try all possible columns occupied on row i.
    int allowed=0,forced=0;
    for(int j=0;j<6;j++){
        if(c[j])allowed|=1<<j;
        if(c[j]==6-i)forced|=1<<j;
    }
    for(int m=allowed;;m=(m-1)&allowed){
        if(__builtin_popcount(m)==d[i] && (forced&m)==forced){
            P next=c;
            for(int j=0;j<6;j++)if(m>>j&1)next[j]--;
            supports(i+1,d,next,g|(U(m)<<(6*i)));
        }
        if(!m)break;
    }
}
void init(){
    P p={0,1,2,3,4,5};
    int n=0;
    do perm[n++]=p;while(next_permutation(p.begin(),p.begin()+5));
    assert(n==G);
    for(int i=0;i<G;i++){
        for(int j=0;j<6;j++)p[perm[i][j]]=j;
        invp[i]=lower_bound(perm,perm+G,p)-perm;
        assert(invp[i]<G && perm[invp[i]]==p);
    }
    Axis a={0,1,2};
    do axes.push_back(a);while(next_permutation(a.begin(),a.end()));
    for(int i=0;i<6;i++){
        P d={4,4,4,4,4,0}; d[i]++;
        degrees.push_back(d);
    }
    for(P r:degrees)for(P c:degrees)supports(0,r,c,0);
    assert((int)norms.size()==graphCount);
    for(auto &kv:norms){
        auto &pr=kv.second;
        assert((int)pr.maps.size()*orbitSize.at(pr.rep)==G*G);
        for(auto m:pr.maps)assert(transform(kv.first,m.a,m.b)==pr.rep);
    }
    cerr<<"Labelled support graphs "<<graphCount<<", representatives "<<orbitSize.size()<<"\n";
}

U projection(const Core &t,int i,int j){
    U g=0;
    for(auto r:t)g|=bit(r[i],r[j]);
    assert(__builtin_popcountll(g)==21);
    return g;
}
// For fixed support coordinates, the least possible coloring relabels
// the 5 nonblank colors in order of first occurrence. All 5 occur.
Key canon(const Core &t,int &stabilizer){
    Key best={~U(0),~U(0)};
    stabilizer=0;
    for(auto a:axes){
        auto &pr=norms.at(projection(t,a[0],a[1]));
        if(pr.rep>best.first)continue;
        for(auto m:pr.maps){
            int z[36];
            for(auto r:t)z[6*perm[m.a][r[a[0]]]+perm[m.b][r[a[1]]]]=r[a[2]];
            int color[6]={-1,-1,-1,-1,-1,5};
            int next=0;
            U code=0;
            for(U b=pr.rep;b;b&=b-1){
                int v=z[__builtin_ctzll(b)];
                if(color[v]==-1)color[v]=next++;
                code=8*code+color[v];
            }
            assert(next==5);
            Key k={pr.rep,code};
            if(k<best){ best=k;stabilizer=1; }
            else if(k==best)stabilizer++;
        }
    }
    assert(stabilizer>0 && fullGroup%stabilizer==0);
    return best;
}
string decode(Key k){
    string w;
    int i=20;
    for(U b=k.first;b;b&=b-1){
        int j=__builtin_ctzll(b);
        w+=char('0'+j/6);w+=char('0'+j%6);w+=char('0'+((k.second>>(3*i))&7));i--;
    }
    assert(i==-1);
    return w;
}
int blanks(const Core &t){
    int k=0;
    for(auto r:t)for(int x:r)k+=x==5;
    return k;
}
void validate(const Core &t){
    for(int i=0;i<3;i++){
        P d={};
        for(auto r:t){
            assert(0<=r[i] && r[i]<=5);
            d[r[i]]++;
        }
        assert(find(degrees.begin(),degrees.end(),d)!=degrees.end());
        projection(t,i,(i+1)%3);
    }
}
Core parse(const string& s){
    assert(s.size()==63);
    Core t;
    for(int i=0;i<21;i++)for(int j=0;j<3;j++)t[i][j]=s[3*i+j]-'0';
    validate(t);
    return t;
}

struct Counts{ long long projections=0; int aut=0; };
map<Key,Counts> seen;
int rowMask[6],colMask[6],used[6],found[2];
Core t;
int supportWeight;
void color(int step,int next){
    if(step==21){
        if(next<5)return;
        for(int i=0;i<5;i++)if(used[i]<4)return;
        int h;
        Key key=canon(t,h);
        found[used[5]]++;
        auto &item=seen[key];
        if(!item.aut)item.aut=h;
        assert(h==item.aut);
        item.projections+=G*supportWeight;
        return;
    }
    int i=t[step][0],j=t[step][1];
    int banned=rowMask[i]|colMask[j];
    int need=0;
    for(int x=0;x<5;x++)need+=max(0,4-used[x]);
    if(need>21-step)return;
    for(int x=0;x<6;x++){
        if(banned>>x&1)continue;
        if(x==5 ? used[x]>=1 : (x>next || used[x]>=5))continue;
        t[step][2]=x;
        used[x]++;
        rowMask[i]|=1<<x;
        colMask[j]|=1<<x;
        color(step+1,next+(x<5 && x==next));
        rowMask[i]^=1<<x;
        colMask[j]^=1<<x;
        used[x]--;
    }
}
void generate(){
    for(auto [m,w]:orbitSize){
        supportWeight=w;
        int u=0;
        for(U b=m;b;b&=b-1){
            int j=__builtin_ctzll(b);
            t[u++]={j/6,j%6,0};
        }
        assert(u==21);
        found[0]=found[1]=0;
        color(0,0);
        cerr<<"Support "<<m<<" orbit "<<w<<" colored Z full "<<found[0]<<" Z one blank "<<found[1]<<"\n";
    }
    array<long long,4> raw={},classes={};
    map<int,int> autos;
    map<array<int,3>,int> defects;
    for(auto [k,v]:seen){
        assert(v.projections==fullGroup/v.aut);
        string s=decode(k);
        auto r=parse(s);
        int h;
        assert(canon(r,h)==k && h==v.aut);
        int b=blanks(r);
        raw[b]+=v.projections;
        classes[b]++;
        autos[h]++;
        array<int,3> defectsHere={};
        for(auto row:r){
            int a=count(row.begin(),row.end(),5);
            if(a)defectsHere[a-1]++;
        }
        defects[defectsHere]++;
        cout<<s<<"\n";
    }
    cerr<<"Orbits "<<seen.size()<<"\n";
    for(int b=0;b<4;b++)cerr<<"Blanks "<<b<<" labelled "<<raw[b]<<" orbits "<<classes[b]<<"\n";
    for(auto [d,c]:defects)cerr<<"Rows missing 1,2,3 anchors "<<d[0]<<" "<<d[1]<<" "<<d[2]<<" orbits "<<c<<"\n";
    for(auto [a,c]:autos)cerr<<"Stabilizer "<<a<<" orbits "<<c<<"\n";
}
void compare(const char* filename){
    ifstream f(filename);assert(f);
    string s;
    set<Key> found;
    int n=0;
    while(f>>s){
        int a;
        Key k=canon(parse(s),a);
        assert(seen.count(k)==1 && seen.at(k).aut==a);
        found.insert(k);
        n++;
    }
    cerr<<"External list "<<n<<" cores, covers "<<found.size()<<" of "<<seen.size()<<" orbits\n";
    assert(found.size()==seen.size());
}
int main(int argc,char**argv){
    init();generate();
    if(argc>1)compare(argv[1]);
}
