// Verify coverage without choosing canonical representatives. Expand
// every supplied array to a set of closed walks on S5. The bitmap is
// indexed by the first five neighbor choices in each length-six walk.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using P=array<int,5>;
P p[120];
int mult[120][120],iv[120],rankAt[120][120],renameBy[120][120];
int id(P x){
    int i=lower_bound(p,p+120,x)-p;
    assert(i<120 && p[i]==x);
    return i;
}
int main(){
    P x={0,1,2,3,4};
    int n=0;
    do p[n++]=x; while(next_permutation(x.begin(),x.end()));
    assert(n==120);
    for(int i=0;i<n;i++){
        int deg=0;
        for(int j=0;j<n;j++){
            bool ok=true;
            for(int a=0;a<5;a++){
                x[a]=p[i][p[j][a]];
                if(p[i][a]==p[j][a])ok=false;
            }
            mult[i][j]=id(x);
            if(!mult[i][j])iv[i]=j;
            rankAt[i][j]=ok?deg++:-1;
        }
        assert(deg==44);
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        renameBy[i][j]=mult[iv[i]][mult[j][i]];
    // Count all six-step closed walks by splitting after three steps.
    long long total=0;
    for(int j=0;j<n;j++){
        int w=0;
        for(int a=0;a<n;a++)if(rankAt[0][a]>=0)
            for(int b=0;b<n;b++)if(rankAt[a][b]>=0&&rankAt[b][j]>=0)w++;
        total+=1LL*w*w;
    }
    vector<bool> seen(44*44*44*44*44,false);
    string s;int lines=0,hits=0;
    while(cin>>s){
        assert(s.size()==25);lines++;
        int A[4][4]={};
        int pos[5][2]={{1,3},{2,1},{3,2},{2,0},{3,0}};
        for(int k=0;k<5;k++){
            for(int t=0;t<5;t++)x[t]=s[5*k+t]-'0';
            A[pos[k][0]][pos[k][1]]=id(x);
        }
        array<int,4> q={0,1,2,3};
        do {
            auto m=[&](int i,int j){return A[q[i]][q[j]];};
            // Change to the walk tree: 01,02,03,12,10,20,30.
            // r and c map new labels to the given array's labels.
            int c[4]={0,m(0,1),m(0,2),m(0,3)},r[4]={};
            r[1]=mult[iv[m(1,2)]][c[2]];
            c[0]=mult[m(1,0)][r[1]];
            for(int i:{2,3})r[i]=mult[iv[m(i,0)]][c[0]];
            auto v=[&](int i,int j){return mult[iv[c[j]]][mult[m(i,j)][r[i]]];};
            assert(!(v(0,1)|v(0,2)|v(0,3)|v(1,2)|v(1,0)|v(2,0)|v(3,0)));
            int w[5]={v(1,3),v(2,3),v(2,1),v(3,1),v(3,2)};
            for(int label=0;label<n;label++){
                int a=0,code=0;
                for(int u:w){
                    int b=renameBy[label][u],idx=rankAt[a][b];
                    assert(0<=idx && idx<44);
                    code=44*code+idx;
                    a=b;
                }
                assert(rankAt[a][0]>=0);
                if(!seen[code]){seen[code]=true;hits++;}
            }
        }while(next_permutation(q.begin(),q.end()));
    }
    cout<<"Supplied cores "<<lines<<"\nNumber of closed walks "<<total
        <<"\nDistinct walks regenerated "<<hits<<"\n";
    assert(lines==21601 && total==hits && total==60708460);
}
