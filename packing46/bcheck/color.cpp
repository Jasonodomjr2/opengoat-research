// Alternative plain row extension by restricted-growth strings.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
#include <string>
#include <omp.h>
using namespace std;
using M=uint32_t;
using Count=long long;
int card(M m){return __builtin_popcount(m);}
int first(M m){return __builtin_ctz(m);}
constexpr M All=(1u<<21)-1;
struct Group{
    M seen=0;
    int taken=0,k=0,anchor[6]={};
};
struct State{
    Group gs[7];
    M occ[15]={},conflict[21]={};
    int order[7]={},hole[7][21]={},n[7]={};
    M point[7][6]={};
    Count groups=0,complete=0;
    FILE* fp;
    void run(const string& s){
        assert(s.size()==63);
        for(int i=0;i<21;i++)for(int t=0;t<3;t++){
            int a=s[3*i+t]-'0';
            assert(0<=a&&a<=5);
            if(a!=5)occ[5*t+a]|=1u<<i;
        }
        for(M m:occ){
            assert(card(m)==4||card(m)==5);
            for(M q=m;q;q&=q-1)conflict[first(q)]|=m;
        }
        assign(0,0);
    }
    void assign(int a,int used){
        if(a==15){layout();return;}
        int typ=1<<(a/5);
        for(int j=0;j<min(used+1,7);j++){
            auto& g=gs[j];
            if((g.taken&typ)||(g.seen&occ[a]))continue;
            if(card(g.seen|occ[a])+3*(5-g.k)>21)continue;
            assert(g.k<3);g.taken|=typ;g.seen|=occ[a];g.anchor[g.k++]=a;
            assign(a+1,max(j+1,used));
            g.taken^=typ;g.seen^=occ[a];--g.k;
        }
    }
    void layout(){
        groups++;
        for(int j=0;j<7;j++){
            order[j]=j;n[j]=0;
            for(M z=All^gs[j].seen;z;z&=z-1)hole[j][n[j]++]=first(z);
            for(int k=0;k<6;k++)point[j][k]=k<gs[j].k?occ[gs[j].anchor[k]]:0;
        }
        sort(order,order+7,[&](int a,int b){return n[a]<n[b]||(n[a]==n[b]&&a<b);});
        start(0);
    }
    void start(int level){
        if(level==7){save();return;}
        int j=order[level];
        auto& g=gs[j];
        M rows=All^g.seen;
        int score[21];
        for(M z=rows;z;z&=z-1){int r=first(z);score[r]=card(conflict[r]&rows);}
        sort(hole[j],hole[j]+n[j],[&](int a,int b){return score[a]>score[b]||(score[a]==score[b]&&a<b);});
        color(level,j,0,g.k,n[j]-3*(6-g.k));
    }
    void color(int level,int j,int ix,int used,int extra){
        if(ix==n[j]){
            assert(extra==0&&used==6);
            M saved[21]={};
            for(int y=gs[j].k;y<6;y++){
                M m=point[j][y];assert(card(m)>=3);
                for(M z=m;z;z&=z-1){
                    int r=first(z);saved[r]=conflict[r];conflict[r]|=m;
                }
            }
            start(level+1);
            for(int x=0;x<n[j];x++){int r=hole[j][x];conflict[r]=saved[r];}
            return;
        }
        int x=hole[j][ix];
        for(int y=gs[j].k;y<min(used+1,6);y++){
            M &m=point[j][y];
            if(m&conflict[x])continue;
            int price=card(m)>=3;
            if(price>extra)continue;
            m|=1u<<x;
            color(level,j,ix+1,max(used,y+1),extra-price);
            m^=1u<<x;
        }
    }
    void save(){
        complete++;
        string s;
        for(int g=0;g<7;g++)for(int x=0;x<6;x++)
            s+=char('0'+(x<gs[g].k?gs[g].anchor[x]/5:3));
        s+=' ';
        for(int r=0;r<21;r++)for(int g=0;g<7;g++){
            int a=-1;
            for(int x=0;x<6;x++)if(point[g][x]&(1u<<r)){assert(a<0);a=x;}
            assert(a>=0);s+=char('0'+a);
        }
        s+='\n';fwrite(s.data(),1,s.size(),fp);
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    FILE* detail=fopen(argv[2],"w");assert(detail);
    FILE* f=fopen(argv[1],"w");assert(f);
    vector<string> in;string s;
    while(cin>>s)in.push_back(s);
    vector<array<Count,2>> stats(in.size());
    #pragma omp parallel for schedule(dynamic,10)
    for(int i=0;i<(int)in.size();i++){
        State a;a.fp=f;a.run(in[i]);stats[i]={a.groups,a.complete};
    }
    int r=fclose(f);assert(r==0);
    Count alive=0,part=0,full=0;
    for(size_t i=0;i<in.size();i++){
        auto [a,b]=stats[i];alive+=a>0;part+=a;full+=b;
        fprintf(detail,"%s %lld %lld\n",in[i].c_str(),a,b);
        if(b)cout<<in[i]<<" "<<b<<"\n";
    }
    r=fclose(detail);assert(r==0);
    cout<<"Patterns "<<in.size()<<"\nWith groupings "<<alive<<"\nGroupings "<<part<<"\nPlain arrays "<<full<<"\n";
}
