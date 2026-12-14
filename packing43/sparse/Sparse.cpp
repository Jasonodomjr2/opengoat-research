// Jasonodomjr2 with ChatGPT. Reduced finite cases for the 43-point packing.
// Derived from exact/extension/search.cpp. No extension search is used.
// Build with g++ -std=c++20 -O3 -march=native Sparse.cpp -o sparse
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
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
array<int,3> rep3[720][720];
int compose[720][720];

vector<array<int,3>> seeds(){
    for(int x=0;x<P;x++)for(int y=0;y<P;y++){
        Row tmp;
        for(int i=0;i<6;i++)tmp[rows[x][i]]=rows[y][i];
        compose[x][y]=indexof(tmp);
    }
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
        reps.insert(best);rep3[a][b]=rep3[b][a]=best;
    }
    return {reps.begin(),reps.end()};
}

template<int W> struct Mask{
    U v[W]{};
    void set(int j){assert(j<64*W);v[j/64]|=U(1)<<(j%64);}
    Mask operator&(const Mask& o)const{
        Mask ans;
        for(int j=0;j<W;j++)ans.v[j]=v[j]&o.v[j];
        return ans;
    }
    Mask operator|(const Mask& o)const{
        Mask ans;
        for(int j=0;j<W;j++)ans.v[j]=v[j]|o.v[j];
        return ans;
    }
    int count()const{
        int n=0;
        for(U x:v)n+=popcount(x);
        return n;
    }
};
// In the four-common-miss case we need 15 outside words, of which
// at least 11 are permutations. For five common misses, every outside
// word is a permutation and the ordinary leave bound is six or eight.
template<int length, bool fiveCommon> struct Engine{
    static constexpr int W=3, B=3;
    static constexpr int mint=fiveCommon ? length : 11;
    static constexpr int budgetLimit=2*length-24;
    using Bits=Mask<W>;
    Bits none[720],once[720];
    array<int,3> root;
    bool dominated(int n,int group,int x){
        if(sizes[group]!=sizes[0])return false;
            for(int a=first[group];a<n-1;a++)
            for(int b=a+1;b<n;b++){
                int k=pick[a];
                if(rep3[compose[k][pick[b]]][compose[k][x]] < root)return true;
            }
            return false;
    }
    int target=11;
    int extras[3331],numextra=0; int pick[18]{},cls[18]{},sizes[5]{},first[5]{};
    unsigned long long nodes[20]{},complete=0;
    long long hits=0,extensions=0;
    int words=0;
    U compat[720][54]{};
    struct Extra{int id,g,c;};
    void print(int n){
        assert(n==length);
        int misses=0,deg[length]{};
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            int matches=agr[pick[i]][pick[j]]+(cls[i]==cls[j]);
            assert(matches<=1);
            if(!matches){misses++;deg[i]++;deg[j]++;}
        }
        assert(misses<=budgetLimit);
        if constexpr(!fiveCommon){
            // Six missed pairs are allowed only when they form a matching.
            if(misses==6 && *max_element(deg,deg+length)>1)return;
            bool possible=false;
            for(int c=0;c<6;c++)for(int g=0;g<5;g++){
                bool ok=true;
                for(int i=0;i<n;i++){
                    int cnt=cls[i]==g;
                    for(int j=0;j<6;j++)if(j!=c&&rows[pick[i]][j]==0)cnt++;
                    if(cnt>1)ok=false;
                }
                if(ok)possible=true;
            }
            if(!possible)return;
        }
        if constexpr(length!=14){
        fprintf(stderr,"Witness with %d ordinary rows, %d misses",n,misses);
        for(int i=0;i<n;i++)fprintf(stderr," %03d/%d",pick[i],cls[i]);
        fprintf(stderr,"\n");
        }
        hits++;
    }
    struct Item{int id,cost;};
    // Enumerate permutations grouped by first symbol. A candidate stores its
    // number of zero tail agreements with the selected permutations.
    void solve(int n,int group,int left,int budget,Item *cand,int count,const Bits& prevfree,const Bits& current,const Bits& future){
        nodes[n]++;
        if(!fiveCommon && group==4 && sizes[4]>1)return;
        if(!left){
            if(group==4){
                complete++;
                if(n==length){print(n);return;}
                startExtras(n,budget);
                return;
            }
            int nex=group+1;
            for(int a=min({sizes[group],target-n});a>=0&&a*(4-group)>=target-n;a--){
                first[nex]=n;sizes[nex]=a;
                solve(n,nex,a,budget,cand,count,prevfree|current,future,future);
            }
            return;
        }
        if(count<target-n)return;
        int prev=n==first[group]||n==B?-1:pick[n-1];
        for(int u=0;u<count;u++){
            int i=cand[u].id;
            if(i<=prev)continue;
            if(group>=2&&n==first[group]&&sizes[group-1]==sizes[group] &&i<pick[first[group-1]])continue;
            bool valid=true;
            for(int j=first[group];j<n;j++)if(agr[i][pick[j]]){valid=false;break;}
            if(!valid)continue;
            int cost=cand[u].cost-(n-first[group]);
            if(cost>budget)continue;
            int b=budget-cost;
            if(dominated(n,group,i))continue;
            auto pre=prevfree&once[i],cur=current&none[i],fut=future&once[i];
            int costzero=(pre|cur|fut).count();
            if(costzero+b<length-target)continue;
            pick[n]=i;cls[n]=group;
            if(n+1==target){
                solve(n+1,group,left-1,b,cand,0,pre,cur,fut);
                continue;
            }
            Item next[720];int used=0,hist[24]={},validCount=0;
            for(int v=0;v<count;v++){
                int j=cand[v].id,a=agr[i][j];if(a>=2)continue;
                int full=cand[v].cost+(a==0);
                
                // Future classes pay the full cost. A later row of this
                // class can discount all the current same-class rows.
                int mincost=full;
                if(left>=2&&a==0&&j>i){
                    int t=first[group];for(;t<n;t++)if(agr[j][pick[t]])break;
                    if(t==n){mincost=full-(n+1-first[group]);validCount++;}
                }
                if(mincost>b)continue;
                hist[mincost]++;
                next[used++]={j,full};
            }
            if(used<target-1-n||validCount<left-1)continue;
            int need=target-1-n, spare=b;
            for(int t=0;t<=b &&need>0;t++){int k=min(need,hist[t]);need-=k; spare-=t*k;}
            if(need||spare<0||costzero+spare<length-target)continue;
            pick[n]=i;cls[n]=group;
            solve(n+1,group,left-1,b,next,used,pre,cur,fut);
        }
    }
    // Append repeated-zero tails in order. Each can use any of the five
    // available first symbols, subject to size and agreement constraints.
    void extend(int n,int budget,Extra*cand,int count){
        nodes[n]++;
        int need=length-n;
        for(int u=0;u<=count-need;u++){
            auto [x,g,c]=cand[u];
            if(sizes[g]==6)continue;
            pick[n]=x;cls[n]=g;
            if(need==1){print(n+1);continue;}
            int b=budget-c;
            Extra next[600];int used=0,mincost=1000;
            for(int v=u+1;v<count;v++){
                auto [y,h,d]=cand[v];
                int a=agr[x][y]+(g==h);if(a>1)continue;
                int cost=d+1-a;if(cost>b)continue;
                if(g==h)continue;
                assert(used<600);next[used++]={y,h,cost};mincost=min(mincost,cost);
            }
            if(used>=need-1 && (need-1)*mincost<=b){
                sizes[g]++;extend(n+1,b,next,used);sizes[g]--;
            }
        }
    }
    void startExtras(int n,int budget){
        Extra next[600];
        int need=length-n;
        int used=0, count=0;int hist[24]={};
        for(int w=0;w<words;w++){
            U mask=~U(0);
            for(int j=B;j<n&&mask;j++)mask&=compat[pick[j]][w];
            while(mask){
                int i=extras[64*w+countr_zero(mask)];mask&=mask-1;
                if(zeros[i]!=2)continue;
                int miss=n, filled=0;
                for(int j=0;j<n;j++){
                    int h=agr[i][pick[j]];
                    miss-=h;filled|=h<<cls[j];
                }
                int cheapest=1<<20;
                for(int g=0;g<5;g++)if(!(filled&(1<<g)) &&sizes[g]<6){
                    int cost=miss-sizes[g];
                    if(cost>budget) continue;
                    assert(used<600);next[used++]={i,g,cost};cheapest=min(cheapest,cost);
                }
                if(cheapest<=budget){hist[cheapest]++;count++;}
            }
        }
        if(count<need)return;
        int k=need,b=budget;
        for(int i=0;i<=budget&&k;i++){int a=min(k,hist[i]);b-=a*i;k-=a;}
        if(b<0)return;
        extensions++;
        extend(n,budget,next,used);
    }
    void run(array<int,3> seed){
        root=seed;copy(seed.begin(),seed.begin()+B,pick);
        for(int i=P;i<N;i++)if(zeros[i]==2&&agr[i][pick[0]]<2&&agr[i][pick[1]]<2&&agr[i][pick[2]]<2)extras[numextra++]=i;
        Item cand[720];int cnt=0;
        for(int i=0;i<P;i++){
            int c=0,j=0;
            for(;j<B;j++){int a=agr[i][pick[j]];if(a>=2)break;c+=a==0;}
            if(j==B)cand[cnt++]={i,c};
        }
        words=(numextra+63)/64;
        for(int i=0;i<P;i++)for(int j=0;j<numextra;j++)
            if(agr[i][extras[j]]<2)compat[i][j/64]|=U(1)<<(j%64);
        Bits pre,cur,fut;int z=0;
        for(int j=0;j<numextra;j++){
            int x=extras[j];
            if(zeros[x]!=2)continue;
            int a=0;
            for(int i=0;i<B;i++)a+=agr[pick[i]][x];
            if(a!=0&&a!=B)continue;
            if(a==0)cur.set(z);
            if(a==B)fut.set(z);
            for(int i=0;i<P;i++){
                if(!agr[i][x])none[i].set(z);
                if(agr[i][x]==1)once[i].set(z);
            }
            z++;
        }
        for(target=mint;target<=length;target++)
            for(int k=B;k<=6;k++)if((fiveCommon ? 5*k : 4*k+1)>=target){
                sizes[0]=k;
                solve(B,0,k-B,budgetLimit,cand,cnt,pre,cur,fut);
            }
    }
};
template<int length, bool fiveCommon>
bool run(const vector<array<int,3>>& roots,const char* name){
    unsigned long long total=0,hits=0,leaves=0;
    for(int k=0;k<40;k++){
        Engine<length,fiveCommon> a;
        a.run(roots[k]);
        auto n=accumulate(a.nodes,a.nodes+20,0ULL);
        printf("%s %d %llu %llu %lld %lld\n",name,k,n,a.complete,a.extensions,a.hits);
        fflush(stdout);
        hits+=a.hits;leaves+=a.complete;total+=n;
    }
    printf("%s total %llu complete %llu hits %llu\n",name,total,leaves,hits);
    fflush(stdout);
    return length==14 ? hits>0 : hits==0;
}

int main(){
    init();
    auto roots=seeds();
    assert(roots.size()==40);
    if(!run<14,true>(roots,"control"))return 1;
    if(!run<15,true>(roots,"M5A"))return 2;
    if(!run<16,true>(roots,"M5B"))return 3;
    if(!run<15,false>(roots,"FifteenSearch"))return 4;
    return 0;
}
