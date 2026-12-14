// Necessary conditions for 23 rows, seven columns, six symbols per column.
// Unified test for a six-row class or a five-row class with <=7 uncovered incidences.
// For target=17 it suffices to find 17 permutations with at most 11 uncovered pairs.
// Such a system immediately yields a 23-row array with a six-row class.
// For 11..16 permutations the cost reserved for missing the five-row class
// is at least 18-target. The remaining budget is target-7.
// The normalization of the marked symbols follows Sadhu, arXiv:2608.01606.
// Compile with g++ -O3 -std=c++20 -fopenmp unified.cpp -o unified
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
struct Engine{
    int target=11;
    int extras[3331],numextra=0; int pick[18]{},cls[18]{},sizes[5]{},first[5]{};
    unsigned long long nodes[20]{},complete=0;
    struct Item{int id,cost;};
    // Enumerate permutations grouped by first symbol. A candidate stores its
    // number of zero tail agreements with the selected permutations.
    void solve(int n,int group,int left,int budget,Item *cand,int count){
        nodes[n]++;
        if(n==18){
            printf("solution ");for(int i=0;i<n;i++)printf("%d/%d ",pick[i],cls[i]);puts("");fflush(stdout);exit(2);
        }
        if(!left){
            if(group==4){
                complete++;
                if(target==17){
                    printf("found 17 permutation tails with <=11 uncovered pairs\n");exit(2);
                }
                Item extra[3331];int cnt=0;
                for(int z=0;z<numextra;z++){ int i=extras[z];
                    int j=3;for(;j<n;j++)if(agr[i][pick[j]]>1)break;
                    if(j==n)extra[cnt++]={i,0};
                }
                if(cnt>=18-n)extend(n,budget,extra,cnt);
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
            Item next[720];int used=0,hist[12]={},validCount=0;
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
    void extend(int n,int budget,Item*cand,int count){
        nodes[n]++;
        if(n==18){
            int total=0;for(int j=0;j<18;j++)total+=zeros[pick[j]]-1; if(total>7)return;
            if(total+(target-7)-budget>11)return;
            printf("candidate ");for(int i=0;i<n;i++)printf("%d/%d ",pick[i],cls[i]);puts("");fflush(stdout);exit(2);}
        for(int u=0;u<=count-(18-n);u++){
            int i=cand[u].id;int weight[5]={};
            int extra=zeros[i]-2;for(int j=target;j<n;j++)extra+=zeros[pick[j]]-2;if(extra>target-11)continue;
            for(int j=0;j<n;j++)weight[cls[j]]+=agr[i][pick[j]];
            int missed=n;for(auto a:weight)missed-=a;
            for(int g=0;g<5;g++)if(!weight[g]&&sizes[g]<5&&missed-sizes[g]<=budget){
                Item next[3331];int used=0;
                for(int v=u+1;v<count;v++)if(agr[i][cand[v].id]<2)next[used++]=cand[v];
                pick[n]=i;cls[n]=g;
                int b=budget-missed+sizes[g];sizes[g]++;
                extend(n+1,b,next,used);sizes[g]--;
            }
        }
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
        for(target=11;target<=17;target++)
            for(int k=3;k<=(target==17?6:5);k++)if(5*k>=target){sizes[0]=k;solve(3,0,k-3,target==17?11:target-7,cand,cnt);}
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
        printf("%d",k);
        for(int i=3;i<=18;i++)printf(" %llu",a.nodes[i]);
        printf(" %llu\n",a.complete);fflush(stdout);
        }
    }
}
