#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <string>
#include <vector>
#include <iostream>
#include <omp.h>
using namespace std;
using msk=unsigned;
using ll=long long;
int pop(msk x){return __builtin_popcount(x);}
int fst(msk x){return __builtin_ctz(x);}
msk low(msk x){return x&-x;}
const int all=(1<<21)-1;
struct Group{ msk anchors,holes; };
struct Stats{
    ll complete=0,layouts=0,partial[8]={},work[7]={},lay3[6]={};
    int alive=0;
    void add(Stats const& a){
        for(int i=0;i<7;i++)work[i]+=a.work[i];
        for(int i=0;i<8;i++)partial[i]+=a.partial[i];
        for(int i=0;i<6;i++)lay3[i]+=a.lay3[i];
        layouts+=a.layouts;complete+=a.complete;alive+=a.alive;
    }
    void pr()const {
        cerr<<"layouts "<<layouts<<" on "<<alive<<" cores\nlayouts by number of three-anchor groups";
        for(auto a:lay3)cerr<<" "<<a;
        cerr<<"\npartial";
        for(auto a:partial)cerr<<" "<<a;
        cerr<<"\nwork";
        for(auto a:work)cerr<<" "<<a;
        cerr<<"\nfinal "<<complete<<"\n";
    }
};
struct Search{
    Stats stats;
    msk A[15]={},adj[21], rows[7][6];
    Group G[7];
    msk compatible[15]={};
    msk save[7][21];
    string answers;
    void run(string s){
        assert(s.size()==63);
        for(int r=0;r<21;r++)
            for(int g=0;g<3;g++){
                int x=s[3*r+g]-'0';assert(0<=x&&x<=5);
                if(x<5)A[5*g+x]|=1u<<r;
            }
        for(int r=0;r<21;r++)adj[r]=all^(1u<<r);
        for(int i=0;i<15;i++){
            assert(pop(A[i])==4||pop(A[i])==5);
            for(msk m=A[i];m;m-=low(m)){
                int r=fst(m);
                assert((adj[r]&A[i])==(A[i]^(1U<<r)));
                adj[r]&=~A[i];
            }
            for(int j=i+1;j<15;j++)
                if(i/5!=j/5 && !(A[i]&A[j]) && pop(A[i])+pop(A[j])<=9)
                    compatible[i]|=1u<<j;
        }
        layout(0,(1<<15)-1);
        stats.alive=!!stats.layouts;
    }
    // m lists unassigned anchors. Name the next group by its first anchor.
    void layout(int k,msk m){
        if(pop(m)>3*(7-k))return;
        if(!m){
            for(int i=k;i<7;i++)G[i]={0,all};
            stats.layouts++;
            int n3=0;
            for(auto g:G)n3+=pop(g.anchors)==3;
            assert(n3>0);
            stats.lay3[n3]++;

            Group tmp[7];copy(G,G+7,tmp);
            for(int i=1;i<7;i++)for(int j=i;j&&pop(G[j].holes)<pop(G[j-1].holes);j--)swap(G[j],G[j-1]);
            for(int i=0;i<7;i++){
                int u=0;
                for(msk x=G[i].anchors;x;x-=low(x))
                    rows[i][u++]=A[fst(x)];
            }
            solve(0);
            copy(tmp,tmp+7,G);
            return;
        }
        int i=fst(m);
        msk u=low(m);
        G[k]={u,all^A[i]};
        layout(k+1,m^u);
        for(msk z=compatible[i]&m;z;z-=low(z)){
            int j=fst(z);
            msk v=low(z);
            G[k]={u|v,all^A[i]^A[j]};
            layout(k+1,m^u^v);
            for(msk w=compatible[j]&z;w;w-=low(w)){
                int l=fst(w);
                msk h=all^A[i]^A[j]^A[l];
                if(pop(h)==9){
                    G[k]={u|v|low(w),h};
                    layout(k+1,m^u^v^low(w));
                }
            }
        }
    }
    void output(){
        stats.complete++;
        string o;
        for(int g=0;g<7;g++){
            for(msk c=G[g].anchors;c;c-=low(c))o+='0'+fst(c)/5;
            o.append(6-pop(G[g].anchors),'3');
        }
        o+=' ';
        for(int r=0;r<21;r++)for(int g=0;g<7;g++){
            int x=0;while(x<6&&!(rows[g][x]>>r&1))x++;
            assert(x<6);
            o+='0'+x;
        }
        o+='\n';
        answers+=o;
    }
    void solve(int g){
        stats.partial[g]++;
        if(g==7){output();return;}
        fill(g,pop(G[g].anchors),G[g].holes);
    }
    // Assign one remaining point in group g by choosing a clique of
    // uncovered rows. Each point takes at least three and at most six.
    void fill(int g,int t,msk free){
        stats.work[g]++;
        if(t==6){
            assert(!free);
            // Occupied row pairs cannot be used again in later groups.
            for(int h=pop(G[g].anchors);h<6;h++){
                msk x=rows[g][h];
                for(msk q=x;q;q-=low(q)){
                    int r=fst(q);
                    save[g][r]=adj[r];
                    adj[r]&=~x;
                }
            }
            solve(g+1);
            for(msk q=G[g].holes;q;q-=low(q)){
                int r=fst(q);
                adj[r]=save[g][r];
            }
            return;
        }
        assert(free && pop(free)>=3*(6-t));
        // Choose a row in the smallest remaining neighborhood.
        int a=-1,d=30;
        for(msk x=free;x;x-=low(x)){
            int r=fst(x),n=pop(free&adj[r]);
            if(n<2)return;
            if(n<d){d=n;a=r;}
        }
        if(t==5){
            int n=pop(free)-1;
            for(msk x=free;x;x-=low(x))
                if(pop(adj[fst(x)]&free)<n)return;
            rows[g][t]=free;
            fill(g,t+1,0);return;
        }
        // extra bounds the number of members past the first three.
        // Each loop removes the least bit, so the class members after
        // the chosen row a are tested in increasing order.
        int extra=pop(free)-3*(6-t);
        for(msk b=free&adj[a];b;b-=low(b))
            for(msk c=b&adj[fst(b)];c;c-=low(c)){
                msk y=(1u<<a)|low(b)|low(c);
                rows[g][t]=y;
                fill(g,t+1,free^y);
                if(extra>0)longer(g,t,free,y,c&adj[fst(c)],extra);
            }
    }
    void longer(int g,int t,msk free,msk y,msk q,int left){
        for(msk x=q;x;x-=low(x)){
            msk z=y|low(x);
            rows[g][t]=z;
            fill(g,t+1,free^z);
            if(left>1)longer(g,t,free,z,x&adj[fst(x)],left-1);
        }
    }
};
int main(int argc,char** argv){
    assert(argc<=2);
    vector<string> data;string s;
    while(cin>>s)data.push_back(s);
    vector<Stats> rec(data.size());
    vector<string> answers(data.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(size_t i=0;i<data.size();i++){
        Search x;
        x.run(data[i]);
        rec[i]=x.stats;answers[i]=x.answers;
    }
    Stats sum;
    for(auto& a:rec)sum.add(a);
    sum.pr();
    FILE* details=argc==2?fopen(argv[1],"w"):nullptr;
    assert(argc==1||details!=nullptr);
    for(size_t i=0;i<data.size();i++){
        if(!answers[i].empty()){
            cerr<<"Input core "<<(i+1)<<" "<<data[i]<<" arrays "<<rec[i].complete<<"\n";
            cout<<answers[i];
        }
        if(details)fprintf(details,"%s %lld %lld\n",data[i].c_str(),rec[i].layouts,rec[i].complete);
    }
    if(details){int rc=fclose(details);assert(!rc);}
}
