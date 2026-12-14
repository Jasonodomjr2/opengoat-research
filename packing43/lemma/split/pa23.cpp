// Search 23x7 hexary packing arrays with <=11 uncovered pairs.
// Cases: a class of size 6, or a class of size 5 with <=5 uncovered
// incidences when every class has size <=5. See SparseArrays.md.
// Design follows A. Sadhu, arXiv:2608.01606v3, section 4.
// g++ -O3 -march=native -std=c++20 -fopenmp pa23.cpp -o pa23
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <numeric>
using namespace std;
using Row=array<int,6>;
using U=uint64_t;
const int P=720, N=4051;
vector<Row> rows;
int zeros[N];
unsigned char agr[N][N];
int indexof(Row a){return lower_bound(rows.begin(), rows.begin()+P,a)-rows.begin();}
void generate(Row a={},int i=0,int mask=0){
    if(i==6){
        if(count(a.begin(),a.end(),0)>1) rows.push_back(a);
        return;
    }
    for(int j=0;j<=5;j++)if(!(mask & (1<<j))){
        a[i]=j; generate(a,i+1,mask|(j?1<<j:0));
    }
}
void init(){
    Row a{0,1,2,3,4,5};
    do{rows.push_back(a);}while(next_permutation(a.begin(),a.end()));
    generate();assert(rows.size()==N);
    for(int i=0;i<N;i++){
        zeros[i]=count(rows[i].begin(),rows[i].end(),0);
        for(int j=0;j<N;j++)for(int c=0;c<6;c++)agr[i][j]+=rows[i][c]==rows[j][c];
    }
}
// Pick 3 permutation tails in one first-column class. Move one to
// identity by permuting coordinates. Quotient by permuting the 3 rows
// and relabelling marks 1..5, always re-normalizing the new first row.
vector<array<int,3>> seeds(){
    set<array<int,3>> reps;
    for(int a=1;a<P;a++)if(!agr[0][a])
    for(int b=a+1;b<P;b++)if(!agr[0][b]&&!agr[a][b]){
        array<int,3> t{0,a,b}, best=t;
        do{
            for(int s=0;s<120;s++){
                Row u,v;
                for(int i=0;i<6;i++){
                    int k=rows[s][rows[t[0]][i]];
                    u[k]=rows[s][rows[t[1]][i]];
                    v[k]=rows[s][rows[t[2]][i]];
                }
                best=min(best,array<int,3>{0,indexof(u),indexof(v)});
            }
        }while(next_permutation(t.begin(),t.end()));
        reps.insert(best);
    }
    return {reps.begin(),reps.end()};
}
template<int W>struct Bits{
    U v[W]{};
    void set(int i){v[i/64]|=U(1)<<(i%64);}
    void clear(int i){v[i/64]&=~(U(1)<<(i%64));}
    int size()const{int n=0;for(U x:v)n+=popcount(x);return n;}
    Bits operator&(const Bits& b)const{
        Bits r;for(int i=0;i<W;i++)r.v[i]=v[i]&b.v[i];return r;
    }
};
const int W=5;
using Set=Bits<W>;
using Extra=Bits<53>;
struct Engine{
    int pick[21]{},m=0,ids[320]{};
    Set links[320]{};
    Extra ext[320]{};
    long long nodes=0, leaves[21]{}, checked[21]{};
    long long complete=0,found=0;
    // Can 17 or 18 tails be given first letters? The first three
    // share a letter. Letters still unused are interchangeable.
    int members=18;
    bool paint(int t,array<unsigned,20>& adj, unsigned remaining, array<unsigned,5>& classes){
        if(!remaining){
            // c counts uncovered pairs twice. A tail with z zeroes misses
            // z-1 rows in the fixed class. Classes of size 6 force z=1.
            int c=0;
            for(int i=0;i<members;i++)c+=members-1-popcount(adj[i])+2*(zeros[pick[i]]-1);
            for(auto x:classes)c-=popcount(x)*(popcount(x)-1);
            return c<=22;
        }
        int v=0,degree=-1;
        for(unsigned s=remaining;s;s&=s-1){
            int i=countr_zero(s), d=popcount(adj[i]&~remaining);
            if(d>degree){v=i;degree=d;}
        }
        for(auto& c:classes){
            if(!(c&adj[v])&&popcount(c)<23-members){
                c|=1u<<v;
                if(paint(t+1,adj,remaining^(1u<<v),classes))return true;
                c^=1u<<v;
                if(!c)break;
            }
        }
        return false;
    }
    void full(){
        complete++;
        array<unsigned,20> adj{};
        for(int i=0;i<members;i++)for(int j=0;j<members;j++)if(i!=j && agr[pick[i]][pick[j]])adj[i]|=1u<<j;
        array<unsigned,5> c{7};
        if(paint(3,adj,((1u<<members)-1)^7,c)){
            printf("WITNESS %d: ",members);for(int i=0;i<members;i++)printf("%d ",pick[i]);puts("");fflush(stdout);
            found++;exit(0);
        }
    }
    // Enumerate all cliques among compatible repeated-zero tails.
    // Each such tail uses at least two zeros, and there are at most
    // 23 zeros total. Candidate lists shrink by intersecting links.
    void extras(int n,int allowance,int *cand,int count){
        if(n==18){full();return;}
        if(count<18-n)return;
        for(int i=0;i<=count-(18-n);i++){
            int x=cand[i], budget=allowance-zeros[x];if(budget<2*(17-n))continue;
            pick[n]=x;
            int next[N-P], r=0;
            for(int j=i+1;j<count;j++){
                int y=cand[j];if(agr[x][y]<2&&zeros[y]+2*(16-n)<=budget)next[r++]=y;
            }
            extras(n+1,budget,next,r);
        }
    }
    void test(int n,const Extra& e){
        leaves[n]++;
        // Six-row fixed class: every other tail is a permutation.
        if(n==17){members=17;full();members=18;}
        if(n>=19){printf("inspect size %d\n",n);fflush(stdout);abort();}
        // Five-row fixed class: extend n permutation tails to 18 tails.
        if(e.size()<18-n)return;
        int opts[N-P],r=0;
        for(int j=0;j<53;j++)for(U s=e.v[j];s;s&=s-1){
            int x=P+64*j+countr_zero(s);
            // n single zeros plus 17-n double zeros leave at most n-11.
            if(zeros[x]<=n-11)opts[r++]=x;
        }
        if(r<18-n)return;
        checked[n]++;
        extras(n,23-n,opts,r);
    }
    // Color the remaining permutation candidates greedily and search
    // compatible subsets in reverse color order. The prefix ending in
    // color c contributes at most c further permutation tails.
    void clique(int n,Set cand,Extra e){
        nodes++;
        if(n>=13)test(n,e);
        int order[320],color[320],r=0,k=0;
        Set left=cand;
        for(;;){
            Set available=left;int before=r;
            k++;
            for(int j=0;j<W;j++)while(available.v[j]){
                int i=j*64+countr_zero(available.v[j]);
                order[r]=i;color[r++]=k;
                left.clear(i);available.clear(i);
                for(int z=j;z<W;z++) available.v[z]&=~links[i].v[z];
            }
            if(before==r)break;
        }
        while(r--){
            if(n+color[r]<13)return;
            int i=order[r];
            cand.clear(i);
            pick[n]=ids[i];
            clique(n+1,cand&links[i],e&ext[i]);
        }
    }
    void run(array<int,3> seed){
        copy(seed.begin(),seed.end(),pick);
        Set cand;Extra e;
        for(int i=0;i<N;i++)if(agr[i][seed[0]]<2&&agr[i][seed[1]]<2&&agr[i][seed[2]]<2){
            if(i<P){assert(m<320);ids[m]=i;cand.set(m++);}
            else e.set(i-P);
        }
        for(int i=0;i<m;i++){
            for(int j=0;j<m;j++)if(agr[ids[i]][ids[j]]<2)links[i].set(j);
            for(int j=P;j<N;j++)if(agr[ids[i]][j]<2)ext[i].set(j-P);
        }
        clique(3,cand,e);
    }
};
int main(int argc,char**argv){
    init();auto roots=seeds();assert(roots.size()==40);
    int end=argc>1?atoi(argv[1]):40;
    if(argc>2 || end<1 || end>40) return 64;
    #pragma omp parallel for schedule(dynamic)
    for(int k=0;k<end;k++){
        Engine a;a.run(roots[k]);
        #pragma omp critical
        {
        printf("%d %d %lld",k,a.m,a.nodes);
        for(int i=13;i<19;i++)printf(" %lld/%lld",a.checked[i],a.leaves[i]);
        printf(" %lld %lld\n",a.complete,a.found);fflush(stdout);
        }
    }
}
