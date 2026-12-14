// Partial Latin arrays encoding the plain rows in Case B.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using ll=long long; using ull=uint64_t;
using Perm=array<int,6>;
using Triple=array<int,3>;
using Part=array<Triple,21>;
using Key=array<char,63>;
using Transform=pair<Perm,Perm>;
int deg[2][6]={{5,4,4,4,4,0},{4,4,4,4,4,1}};
array<vector<Perm>,2> perms;
inline ull bit(int r,int c){return 1ULL<<(6*r+c);}
struct Projection {
    ull canon=0;
    vector<Transform> tr;
};
struct Projector {
    int a,b;
    unordered_map<ull,Projection> table;
    vector<ull> canon;
    Projector(int a,int b):a(a),b(b){}
    // Save a representative of each projection and all maps taking
    // a labeled projection back to that representative.
    void add(ull k) {
        if(table.count(k))return;
        canon.push_back(k);
        for(auto R:perms[a])for(auto C:perms[b]){
            ull m=0;
            for(int x=0;x<6;x++)for(int y=0;y<6;y++)
               if(k&bit(R[x],C[y]))m|=bit(x,y);
            auto& p=table[m];p.canon=k; p.tr.emplace_back(R,C);
        }
    }
    // List rows as 6-bit masks, sorted within a fixed degree.
    void rows(int x,int start,ull cur,Perm left){
        if(x==6){
            for(int y=0;y<6;y++)assert(!left[y]);
            add(cur);return;
        }
        for(int s=start;s<64;s++)if(__builtin_popcount(s)==deg[a][x]){
            Perm next=left;bool ok=true;
            for(int y=0;y<6;y++){
                next[y]-=(s>>y)&1;
                if(next[y]<0 || next[y]>5-x){ok=false;break;}
            }
            if(ok)rows(x+1, x<5 && deg[a][x+1]==deg[a][x]?s:0,cur|((ull)s<<(6*x)),next);
        }
    }
    void init(){
        Perm demand;copy(deg[b],deg[b]+6,demand.begin());rows(0,0,0,demand);
        cerr<<"projection "<<a<<b<<": "<<canon.size()<<" classes from "<<table.size()<<" labelings\n";
    }
};
Projector P00(0,0),P01(0,1),P11(1,1);
struct Solver {
    int a,b,c;
    Projector& P;
    Part p;
    int row[6]={},col[6]={},avail[6];
    vector<Triple> orders;
    ll raw=0,weighted=0;
    set<Key> reps;
    Solver(int a,int b,int c):a(a),b(b),c(c),P(a?P11:b?P01:P00){
        Triple t={0,1,2};int dim[3]={a,b,c};
        do if(dim[t[0]]==a && dim[t[1]]==b && dim[t[2]]==c)orders.push_back(t);
        while(next_permutation(t.begin(),t.end()));
        copy(deg[c],deg[c]+6,avail);
    }
    // For every permitted order of the dimensions, normalize the first
    // two by their projection, then the third by first appearance.
    void accept(ull fixed){
        raw++;weighted+=(ll)perms[a].size()*perms[b].size()*perms[c].size()/P.table.at(fixed).tr.size();
        ull least=~0ULL;Key best;best.fill('9');
        for(auto t:orders){
            ull m=0;for(auto q:p)m|=bit(q[t[0]],q[t[1]]);
            assert(__builtin_popcountll(m)==21);
            auto& d=P.table.at(m);
            if(d.canon>least)continue;
            if(d.canon<least){best.fill('9');least=d.canon;}
            for(auto& [R,C]:d.tr) {
                int U[6][6];
                for(auto q:p)U[R[q[t[0]]]][C[q[t[1]]]]=q[t[2]];
                int color[6]={-1,-1,-1,-1,-1,5}; int s=c?0:1;if(!c)color[0]=0;
                Key w;int n=0;
                for(int x=0;x<6;x++)for(int y=0;y<6;y++)if(least&bit(x,y)){
                    int v=U[x][y];
                    if(color[v]<0)color[v]=s++;
                    w[n++]='0'+x;w[n++]='0'+y;w[n++]='0'+color[v];
                }
                assert(n==63);best=min(best,w);
            }
        }
        reps.insert(best);
    }
    // Color the 21 occupied cells. Equal colors form a matching.
    // fresh is the least unused color among equal-degree anchors.
    void dfs(int i,int fresh,ull fixed){
        if(i==21){accept(fixed);return;}
        int x=p[i][0],y=p[i][1],forbid=row[x]|col[y];
        for(int z=0;z<6;z++)if(avail[z] && !(forbid&(1<<z)) && (z<=fresh || z==5)){
            --avail[z];row[x]|=1<<z;col[y]|=1<<z;p[i][2]=z;
            dfs(i+1,fresh+(z==fresh&&z<5),fixed);
            ++avail[z];row[x]^=1<<z;col[y]^=1<<z;
        }
    }
    void run(){
        for(ull m:P.canon){
            int n=0;
            for(int x=0;x<6;x++)for(int y=0;y<6;y++)if(m&bit(x,y))p[n++]={x,y,-1};
            assert(n==21);dfs(0,c?0:1,m);
        }
        cerr<<a<<b<<c<<" raw="<<raw<<" weighted="<<weighted<<" classes="<<reps.size()<<'\n';
        for(auto k:reps)cout.write(k.data(),63)<<'\n';
        cout.flush();
    }
};
int main(){
    for(int i=0;i<2;i++){
        Perm p={0,1,2,3,4,5};
        do perms[i].push_back(p);while(next_permutation(p.begin()+(1-i),p.begin()+5));
    }
    P00.init();P01.init();P11.init();
    for(int m=0;m<=3;m++){Solver(m>2,m>1,m>0).run();}
}
