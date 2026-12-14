#include "wed.cpp"
#include <sstream>
using u128=__uint128_t;
string str(u128 x){string s;do{s+=char(48+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
int k,n,m,b,z;
Seed pick;
ll pivots,leaves,wedges;
int keyscore(int x,const Seed&c,int low){
    int v=0;
    for(int y:c)if(a[x][y]<=1)v+=cost[y]==low?1000:1;
    return v;
}
u128 code() {
   u128 h=0;
   for(int t=0;t<(int)wed.witness.size();t+=2){
      auto [i,j]=wed.edges[wed.witness[t]];
      auto [s,k]=wed.edges[wed.witness[t+1]];
      if(i!=s&&i!=k)swap(i,j);
      if(s!=i)swap(s,k);
      assert(i==s&&j!=k&&a[pick[j]][pick[k]]);
      int top=pick.size()-1;
      h=(h<<12) + ((top-i) + 16*(top-j) + 256*(top-k));
   }
   return h;
}
void rec(const Seed&c){
    int rem=m-pick.size();
    if((int)c.size()<rem){cout<<" F";return;}
    int tot=0;for(int i=0;i<rem;i++)tot+=cost[c[i]];
    int t=rem>0?cost[c[rem-1]]:0;
    if(tot>z){cout<<" L "<<t<<" 0 0";return;}
    int need=b-tot+1;
    if(wed(pick,need)){
        assert(need>0 && (int)wed.witness.size()==2*need);
        leaves++;wedges+=need;
        cout<<" L "<<t<<" "<<need<<" "<<str(code());return;
    }
    if(!rem){cerr<<"Unresolved terminal at "<<n<<" "<<k<<"\n";exit(2);}
    int low=cost[c[0]];
    int x=c[0],best=1<<30;
    for(int i:c) {
       if(cost[i]>low)break;
       int s=keyscore(i,c,low);
       if(s<best)best=s,x=i;
    }
    pivots++;
    Seed r,no;for(int i:c){if(a[x][i]<=1)r.push_back(i);if(i!=x)no.push_back(i);}
    cout<<" "<<x;
    pick.push_back(x);rec(r);pick.pop_back();
    rec(no);
}
int main(){
 populate();
 for(int i=0;i<720;i++)for(int j=0;j<720;j++)a[i][j]=agreements(i,j);
 ifstream f("stages.txt"); int j=0;int prev=0;
 while(f>>k){
    Seed d(k);for(int&i:d)f>>i;
    if(k!=prev)prev=k,j=0;
    for(int h=15;h<=16;h++){
       if(h==16&&k<4)continue;
       n=h;m=n-k;b=2*n-24;z=h==15?(k==3?2:k==4?4:6):k;
       cout<<n<<" "<<k<<" "<<j<<" "<<b<<" "<<z;
       rec(cand(d));cout<<"\n";
    }
    j++;
 }
 cerr<<pivots<<" pivots, "<<leaves<<" wedge leaves, "<<wedges<<" individual wedges\n";
}
