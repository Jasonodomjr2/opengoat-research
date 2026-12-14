#include <algorithm>
#include <string>
#include <chrono>
#include <omp.h>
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
int pairrep[720];
vector<array<int,3>> seeds(){
    for(int x=0;x<P;x++)for(int y=0;y<P;y++){
        Row tmp;
        for(int i=0;i<6;i++)tmp[rows[x][i]]=rows[y][i];
        compose[x][y]=indexof(tmp);
    }
    for(int b=1;b<P;b++)if(!agr[0][b]){
        int best=b;
        for(int k:{b,compose[b][0]})for(int t=0;t<120;t++){
            Row tmp;
            for(int i=0;i<6;i++)tmp[rows[t][i]]=rows[t][rows[k][i]];
            best=min(best,indexof(tmp));
        }
        pairrep[b]=best;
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
    vector<array<int,3>> result{reps.begin(),reps.end()};
    for(int b=1;b<P;b++)if(pairrep[b]==b)result.push_back({0,b,-1});
    return result;
}
int nr=21,emax=12, mint=11,maxt=16,mclass=5;
#include "lift.hpp"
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
template<int W,int B> struct Engine{
    using Bits=Mask<W>;
    Bits none[720],once[720];
    array<int,3> root;
    bool firstok[P];
    int hitseed[P];
    int minCost[11]{};
    void stabilizer(){
        fill(firstok,firstok+P,true);
        // Choose the first appended permutation as the smallest one in
        // its orbit under the setwise stabilizer of the seed.
        for(int m=0;m<B;m++)for(int t=0;t<120;t++){
            auto rename=[&](int i){
                Row y;
                for(int p=0;p<6;p++)
                    y[rows[t][rows[root[m]][p]]]=rows[t][rows[i][p]];
                return indexof(y);
            };
            bool good=true;
            for(int a=0;a<B;a++)
                if(find(root.begin(),root.begin()+B,rename(root[a]))==root.begin()+B)
                    good=false;
            if(good)for(int i=0;i<P;i++)if(rename(i)<i)firstok[i]=false;
        }
    }
    bool dominated(int n,int group,int x){
        if(sizes[group]!=sizes[0])return false;
        if constexpr(B==2){
            return false;
        } else {
            for(int a=first[group];a<n-1;a++)
            for(int b=a+1;b<n;b++){
                int k=pick[a];
                if(rep3[compose[k][pick[b]]][compose[k][x]] < root)return true;
            }
            return false;
        }
    }
    int target=11;
    int extras[3331],numextra=0; int pick[18]{},cls[18]{},sizes[5]{},first[5]{};
    unsigned long long nodes[20]{},complete=0;
    long long hits=0,extensions=0;
    int words=0;
    U compat[720][54]{};
    struct Extra{int id,g,c;};
    long long attempts=0,nodes2=0,candidates2=0;
    void print(int n){
        hits++;
        Lift lift;
        for(int i=0;i<mclass;i++){
            lift.line[i]=U(1)<<5;
            for(int c=1;c<7;c++)lift.line[i]|=U(1)<<(6*c+i+(mclass==5));
        }
        for(int i=0;i<n;i++){
            U pts=U(1)<<cls[i];
            for(int c=1;c<7;c++)pts|=U(1)<<(6*c+rows[pick[i]][c-1]);
            lift.line[mclass+i]=pts;
        }
        lift.init(nr,27-nr,0,false);
        assert(lift.edges<=emax);
        if(lift.run()){
            fprintf(stderr,"WITNESS omit %d\n",lift.omit);
            for(int j=0;j<nr;j++)fprintf(stderr,"%llu ",(unsigned long long)lift.line[j]);
            for(int j=0;j<27-nr;j++)fprintf(stderr,"%llu ",(unsigned long long)lift.choice[j]);
            fprintf(stderr,"\n");fflush(stderr);exit(2);
        }
        attempts+=lift.attempts;nodes2+=lift.nodes;candidates2+=lift.candidates;
    }
    struct Item{int id,cost;};
    // Enumerate permutations grouped by first symbol. A candidate stores its
    // number of zero tail agreements with the selected permutations.
    void solve(int n,int group,int left,int budget,Item *cand,int count,const Bits& prevfree,const Bits& current,const Bits& future){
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
                solve(n,nex,a,budget,cand,count,prevfree|current,future,future);
            }
            return;
        }
        if(count<target-n)return;
        int prev=n==first[group]||n==B?-1:pick[n-1];
        for(int u=0;u<count;u++){
            int i=cand[u].id;
            if(i<=prev||(n==B&&!firstok[i]))continue;
            if(group>=2&&n==first[group]&&sizes[group-1]==sizes[group] &&i<pick[first[group-1]])continue;
            bool valid=true;
            for(int j=first[group];j<n;j++)if(agr[i][pick[j]]){valid=false;break;}
            if(!valid)continue;
            int cost=cand[u].cost-(n-first[group]);
            if(cost>budget)continue;
            int b=budget-cost;
            if(dominated(n,group,i))continue;
            int inc=minCost[n]+hitseed[i];
            if(inc>2)continue;
            minCost[n+1]=inc;
            auto pre=prevfree&once[i],cur=current&none[i],fut=future&once[i];
            int costzero=(pre|cur|fut).count();
            if(costzero+min(b,6-(5*inc+1)/2)<6)continue;
            pick[n]=i;cls[n]=group;
            if(n+1==target){
                solve(n+1,group,left-1,b,cand,0,pre,cur,fut);
                continue;
            }
            Item next[720];int used=0,hist[24]={},validCount=0;
            for(int v=0;v<count;v++){
                int j=cand[v].id,a=agr[i][j];if(a>=2)continue;
                if(left==2&&j<=i)continue;
                if(hitseed[j]+inc>2)continue;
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
            if(need||spare<0||costzero+spare<nr-mclass-target)continue;
            pick[n]=i;cls[n]=group;
            solve(n+1,group,left-1,b,next,used,pre,cur,fut);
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
            for(int j=B;j<n&&mask;j++)mask&=compat[pick[j]][w];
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
        root=seed;stabilizer();
        for(int i=0;i<P;i++)hitseed[i]=2-agr[seed[0]][i]-agr[seed[1]][i];
        copy(seed.begin(),seed.begin()+B,pick);
        for(int i=P;i<N;i++)if(agr[i][pick[0]]<2&&agr[i][pick[1]]<2&&(B==2||agr[i][pick[2]]<2))extras[numextra++]=i;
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
        for(target=mint;target<=maxt;target++)
            for(int k=B;k<=(B==2?2:mclass);k++)if(5*k>=target){sizes[0]=k;solve(B,0,k-B,emax-(nr-mclass-target),cand,cnt,pre,cur,fut);}
    }
};
int main(int argc,char**argv){
    init();auto roots=seeds();assert(roots.size()==45);
    if(argc!=8)return 4;
    int start=atoi(argv[1]),end=atoi(argv[2]);
    nr=atoi(argv[3]);emax=atoi(argv[4]);mint=atoi(argv[5]);maxt=atoi(argv[6]);mclass=atoi(argv[7]);
    assert(start>=40&&start<end&&end<=45&&nr==21&&emax==12&&mint==10&&maxt==10&&mclass==5);
    assert(21<=nr&&nr<=23&&0<=emax&&emax<=18&&mint>=6&&mint<=maxt&&maxt<=nr-mclass);
    assert((mclass==5||mclass==6)&&(mclass!=6||mint==nr-mclass));
    auto clockStart=chrono::steady_clock::now();
    #pragma omp parallel for schedule(dynamic)
    for(int k=start;k<end;k++){
        auto worker=[&](auto& a){
        a.run(roots[k]);
        #pragma omp critical
        {
        auto duration=chrono::duration<double>(chrono::steady_clock::now()-clockStart).count();
        printf("%d %llu %llu %lld %lld %lld %lld %lld %.2f\n",k,accumulate(a.nodes,a.nodes+20,0ULL),a.complete,a.extensions,a.hits,a.attempts,a.candidates2,a.nodes2,duration);fflush(stdout);
        }
        };
        if(k<40){Engine<3,3> a;worker(a);}
        else{Engine<8,2> a;worker(a);}
    }
}
