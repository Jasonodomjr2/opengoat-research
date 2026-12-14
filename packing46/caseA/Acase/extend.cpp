// Enumerate plain-line extensions of each central representative.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
using Mask=unsigned;
int first(Mask m){return __builtin_ctz(m);}
int pop(Mask m){return __builtin_popcount(m);}
Mask group(int i){return 31U<<(5*i);}
using Edges=__uint128_t;
struct Clique{Edges pairs;Mask rows;};
struct Column{Edges pairs;array<Mask,6> parts;};
struct Record{long long full=0,cols=0,pairs=0,triples=0;};
struct Search{
    Mask used[20]={},nb[20]={};
    int H[20][3];
    Edges edge[20][20]={};
    vector<Clique> fours;
    vector<Column> cols;
    Column col;
    Record count;
    void init(const string& s){
        assert(s.size()==25);
        int cell[4][4]={{-1,-1,-1,-1},{-1,-1,-1,0},{3,1,-1,-1},{4,-1,2,-1}};
        for(int r=0;r<20;r++){
            int i=r/5,k=0;
            for(int j=0;j<4;j++)if(i!=j){
                int t=cell[i][j];
                int y=t<0?r%5:s[5*t+r%5]-'0';
                assert(0<=y && y<5);
                H[r][k++]=y;
                used[r]|=1U<<(5*j+y);
            }
        }
        int n=0;
        for(int r=0;r<20;r++)for(int t=0;t<r;t++){
            assert(pop(used[r]&used[t])+(r/5==t/5)<=1);
            if(r/5!=t/5 && !(used[r]&used[t])){
                nb[r]|=1U<<t;nb[t]|=1U<<r;
                edge[r][t]=edge[t][r]=Edges(1)<<n++;
            }
        }
        assert(n==90);
        for(int i=0;i<5;i++)for(Mask b=nb[i]&group(1);b;b&=b-1){
            int j=first(b);
            for(Mask c=nb[i]&nb[j]&group(2);c;c&=c-1){
                int k=first(c);
                for(Mask d=nb[i]&nb[j]&nb[k]&group(3);d;d&=d-1){
                    int l=first(d);
                    fours.push_back({edge[i][j]|edge[i][k]|edge[i][l]|edge[j][k]|edge[j][l]|edge[k][l],
                                     (1U<<i)|(1U<<j)|(1U<<k)|(1U<<l)});
                }
            }
        }
        count.full=fours.size();
    }
    // Triple t omits the row group t. The fourth triple is forced.
    template<int t>
    inline void triples(Mask left,Edges edges){
        constexpr int a=t==0?1:0, b=t<2?2:1, c=3;
        if constexpr(t==3){
            int i=first(left),j=first(left&group(1)),k=first(left&group(2));
            if((nb[i]&(1U<<j)) && (nb[i]&nb[j]&(1U<<k))){
                col.parts[3]=left;
                col.pairs=edges|edge[i][j]|edge[i][k]|edge[j][k];
                cols.push_back(col);
            }
        }else{
            for(Mask x=left&group(a);x;x&=x-1){
                int i=first(x);
                for(Mask y=left&nb[i]&group(b);y;y&=y-1){
                    int j=first(y);
                    for(Mask z=left&nb[i]&nb[j]&group(c);z;z&=z-1){
                        int k=first(z);
                        Mask m=(1U<<i)|(1U<<j)|(1U<<k);
                        col.parts[t]=m;
                        triples<t+1>(left^m,edges|edge[i][j]|edge[i][k]|edge[j][k]);
                    }
                }
            }
        }
    }
    void columns(){
        for(size_t i=0;i<fours.size();i++)for(size_t j=i+1;j<fours.size();j++){
            if(fours[i].rows&fours[j].rows)continue;
            col.parts[4]=fours[i].rows;
            col.parts[5]=fours[j].rows;
            triples<0>(((1U<<20)-1)^fours[i].rows^fours[j].rows,fours[i].pairs|fours[j].pairs);
        }
        count.cols=cols.size();
    }
    void emit(int a,int b,int c,FILE* fp){
        if(!fp)return;
        int arr[20][3];int j=0;
        for(int n:{a,b,c}){
            for(int k=0;k<6;k++)for(Mask u=cols[n].parts[k];u;u&=u-1)arr[first(u)][j]=k;
            j++;
        }
        char s[240];int h=0;
        for(int i=0;i<20;i++){
            for(int x:H[i]){s[h++]='0'+x;s[h++]=' ';}
            for(int x:arr[i]){s[h++]='0'+x;s[h++]=' ';}
        }
        s[239]='\n';fwrite(s,1,240,fp);
    }
    void combine(FILE* fp){
        vector<int> cand;
        for(int i=0;i<(int)cols.size();i++){
            cand.clear();
            for(int j=i+1;j<(int)cols.size();j++)if(!(cols[i].pairs&cols[j].pairs)){
                for(int k:cand)if(!(cols[k].pairs&cols[j].pairs)){
                    count.triples++;
                    emit(i,k,j,fp);
                }
                count.pairs++;cand.push_back(j);
            }
        }
    }
};
int main(int argc,char**argv){
    vector<string> cases;string s;
    while(cin>>s)cases.push_back(s);
    vector<Record> rs(cases.size());
    FILE* fp=argc>1?fopen(argv[1],"w"):nullptr;
    if(argc>1)assert(fp);
    #pragma omp parallel for schedule(dynamic,2)
    for(int i=0;i<(int)cases.size();i++){
        Search st;st.init(cases[i]);st.columns();st.combine(fp);rs[i]=st.count;
    }
    if(fp){assert(!ferror(fp));int ret=fclose(fp);assert(!ret);}
    Record all;long long with3=0,mx=0;
    for(size_t i=0;i<cases.size();i++){
        auto r=rs[i];all.full+=r.full;all.cols+=r.cols;all.pairs+=r.pairs;all.triples+=r.triples;
        with3+=!!r.triples;mx=max(mx,r.cols);
        printf("%s %lld %lld %lld %lld\n",cases[i].c_str(),r.full,r.cols,r.pairs,r.triples);
    }
    fprintf(stderr,"Cores %zu\nFour-cliques %lld\nColumns %lld\nCompatible pairs %lld\nCompatible triples %lld\nCores with triples %lld\nMaximum columns %lld\n",cases.size(),all.full,all.cols,all.pairs,all.triples,with3,mx);
}

