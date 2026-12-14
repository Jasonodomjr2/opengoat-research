// Recheck the class-six and p>=11 five-mark cases for 21 rows.
// Group and row ordering only after the triple. No capacity,
// deficit or edge-budget test during the extension phase.
// Inspired by Sadhu's marked-row normalization, arXiv:2608.01606.
#include <algorithm>
#include <string>
#include <chrono>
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
int nr=21,emax=12, mint=11,maxt=16,mclass=5;
#include "independent.hpp"
struct Engine{
    int target=11;
    int extras[3331],numextra=0; int pick[20]{},cls[20]{},sizes[5]{},first[5]{};
    unsigned long long nodes[20]{},complete=0;
    long long hits=0,extensions=0;
    int words=0;
    U compat[720][54]{};
    struct Extra{int id,g,c;};
    long long tries=0,candidates=0,visited=0;
    void print(int n){
        hits++;
        vector<U> lines;
        for(int i=0;i<mclass;i++){
            U l=U(1)<<5;
            for(int k=1;k<=6;k++)l|=U(1)<<(k*6+i+(mclass==5));
            lines.push_back(l);
        }
        for(int j=0;j<n;j++){
            U l=U(1)<<cls[j];
            for(int k=0;k<6;k++)l|=U(1)<<(6*(k+1)+rows[pick[j]][k]);
            lines.push_back(l);
        }
        for(int g=0;g<7;g++){
            Lift check;
            check.run(lines,g);tries++;visited+=check.nodes;candidates+=check.candidates.size();
        }
    }
    struct Item{int id,cost;};
    // Enumerate permutations grouped by first symbol. A candidate stores its
    // number of zero tail agreements with the selected permutations.
    void solve(int n,int group,int left,int budget,Item *cand,int count){
        nodes[n]++;
        if(!left){
            if(group==4){
                complete++;
                if(n==nr-mclass){print(n);return;}
                startExtras(n,budget);
                return;
            }
            int nex=group+1;
            for(int a=min({sizes[group],target-n});a>=0&&a*(4-group)>=target-n;a--){
                first[nex]=n;sizes[nex]=a;
                solve(n,nex,a,budget,cand,count);
            }
            return;
        }
        if(count<target-n)return;
        int prev=n==first[group]||n==3?-1:pick[n-1];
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
            if(need||spare<0)continue;
            pick[n]=i;cls[n]=group;
            solve(n+1,group,left-1,b,next,used);
        }
    }
    // Append repeated-zero tails in order. Each can use any of the five
    // available first symbols, subject to size and agreement constraints.
    void extend(int n,int budget,Extra*cand,int count){
        nodes[n]++;
        int need=nr-mclass-n;
        for(int u=0;u<=count-need;u++){
            auto [x,g,c]=cand[u];
            if(sizes[g]==mclass)continue;
            pick[n]=x;cls[n]=g;
            if(need==1){print(n+1);continue;}
            int b=budget-c;
            Extra next[600];int used=0,mincost=1000;
            for(int v=u+1;v<count;v++){
                auto [y,h,d]=cand[v];
                int a=agr[x][y]+(g==h);if(a>1)continue;
                int cost=d+1-a;if(cost>b)continue;
                if(g==h&&sizes[h]+1>=mclass)continue;
                assert(used<600);next[used++]={y,h,cost};mincost=min(mincost,cost);
            }
            if(used>=need-1 && (need-1)*mincost<=b){
                sizes[g]++;extend(n+1,b,next,used);sizes[g]--;
            }
        }
    }
    void startExtras(int n,int budget){
        Extra next[600];
        int need=nr-mclass-n;
        int used=0, count=0;int hist[24]={};
        for(int w=0;w<words;w++){
            U mask=~U(0);
            for(int j=3;j<n&&mask;j++)mask&=compat[pick[j]][w];
            while(mask){
                int i=extras[64*w+countr_zero(mask)];mask&=mask-1;
                int miss=n, filled=0;
                for(int j=0;j<n;j++){
                    int h=agr[i][pick[j]];
                    miss-=h;filled|=h<<cls[j];
                }
                int cheapest=1<<20;
                for(int g=0;g<5;g++)if(!(filled&(1<<g)) &&sizes[g]<mclass){
                    int cost=miss-sizes[g]+zeros[i]-2;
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
        copy(seed.begin(),seed.end(),pick);
        for(int i=P;i<N;i++)if(agr[i][pick[0]]<2&&agr[i][pick[1]]<2&&agr[i][pick[2]]<2)extras[numextra++]=i;
        Item cand[720];int cnt=0;
        for(int i=0;i<P;i++){
            int c=0,j=0;
            for(;j<3;j++){int a=agr[i][pick[j]];if(a>=2)break;c+=a==0;}
            if(j==3)cand[cnt++]={i,c};
        }
        words=(numextra+63)/64;
        for(int i=0;i<P;i++)for(int j=0;j<numextra;j++)
            if(agr[i][extras[j]]<2)compat[i][j/64]|=U(1)<<(j%64);
        for(target=mint;target<=maxt;target++)
            for(int k=3;k<=mclass;k++)if(5*k>=target){sizes[0]=k;solve(3,0,k-3,emax-(nr-mclass-target),cand,cnt);}
    }
};
int main(int argc,char**argv){
    init();auto roots=seeds();assert(roots.size()==40);
    if(argc!=8)return 4;
    int start=atoi(argv[1]),end=atoi(argv[2]);
    nr=atoi(argv[3]);emax=atoi(argv[4]);mint=atoi(argv[5]);maxt=atoi(argv[6]);mclass=atoi(argv[7]);
    assert(start>=0&&start<end&&end<=40);
    assert(nr==21&&0<=emax&&emax<=18&&mint>=11&&mint<=maxt&&maxt<=nr-mclass);
    assert((mclass==5||mclass==6)&&(mclass!=6||mint==nr-mclass));
    auto clockStart=chrono::steady_clock::now();
    #pragma omp parallel for schedule(dynamic)
    for(int k=start;k<end;k++){
        Engine a;a.run(roots[k]);
        #pragma omp critical
        {
        auto duration=chrono::duration<double>(chrono::steady_clock::now()-clockStart).count();
        printf("%d %llu %llu %lld %lld %lld %lld %lld %.2f\n",k,accumulate(a.nodes,a.nodes+20,0ULL),a.complete,a.extensions,a.hits,a.tries,a.candidates,a.visited,duration);fflush(stdout);
        }
    }
}
