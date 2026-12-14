// Enumerate central arrays, quotient by labels within the eight groups
// and by common relabeling of the four indices. No self-duality assumed.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using Perm=array<int,5>;
using Code=array<int,5>;
const int S=120;
Perm P[S];
int inv[S], mul[S][S], conjugate[S][S];
vector<int> der, reps, moveToMin[S];
bool apart(int a,int b){
    for(int x=0;x<5;x++) if(P[a][x]==P[b][x])return false;
    return true;
}
int idx(Perm a){auto t=lower_bound(P,P+S,a);assert(t!=P+S && *t==a);return t-P;}
void init(){
    Perm p={0,1,2,3,4};int n=0;
    do{P[n++]=p;}while(next_permutation(p.begin(),p.end()));
    assert(n==S);
    for(int i=0;i<S;i++)for(int j=0;j<S;j++){
        for(int x=0;x<5;x++)p[x]=P[i][P[j][x]];
        mul[i][j]=idx(p);
        if(!mul[i][j])inv[i]=j;
    }
    for(int a=0;a<S;a++) {
        int mn=S;
        for(int g=0;g<S;g++)mn=min(mn,conjugate[g][a]=mul[g][mul[a][inv[g]]]);
        if(apart(a,0)){
            der.push_back(a);
            if(a==mn)reps.push_back(a);
            for(int g=0;g<S;g++)if(conjugate[g][a]==mn)moveToMin[a].push_back(g);
        }
    }
    assert(der.size()==44 && reps.size()==2);
}
bool minimal(Code c){
    auto [a,b,d,e,f]=c;
    int M[4][4]={{-1,0,0,0},{0,-1,0,a},{e,b,-1,0},{f,0,d,-1}};
    array<int,4> q={0,1,2,3};
    do {
        // h[i] and l[j] convert new indices to old row and column labels.
        auto m=[&](int i,int j){return M[q[i]][q[j]];};
        int l[4]={0,m(0,1),m(0,2),m(0,3)};
        int h[4]={0,mul[inv[m(1,2)]][l[2]],mul[inv[m(2,3)]][l[3]],mul[inv[m(3,1)]][l[1]]};
        l[0]=mul[m(1,0)][h[1]];
        auto val=[&](int i,int j){return mul[inv[l[j]]][mul[m(i,j)][h[i]]];};
        Code r={val(1,3),val(2,1),val(3,2),val(2,0),val(3,0)};
        assert(!moveToMin[r[0]].empty());
        for(int g:moveToMin[r[0]]) {
            for(int z=0;z<5;z++){
                int n=conjugate[g][r[z]];
                if(n<c[z])return false;
                if(n>c[z])break;
            }
        }
    }while(next_permutation(q.begin(),q.end()));
    return true;
}
int main(){
    init();long long tested=0,ok=0,weighted=0,kept=0;
    for(int a:reps)for(int b:der)for(int c:der)for(int d0:der)for(int e0:der){
        tested++;
        int d=mul[inv[a]][d0],e=mul[c][e0];
        if(!apart(d,mul[e][b]))continue;
        ok++;weighted+=S/moveToMin[a].size();
        Code r={a,b,c,d,e};
        if(!minimal(r))continue;
        kept++;
        for(int n:r)for(int x:P[n])putchar('0'+x);
        putchar('\n');
    }
    fprintf(stderr,"Trials %lld\nPass sixth face %lld\nOrdered normalized arrays %lld\nRepresentatives %lld\n",tested,ok,weighted,kept);
}
