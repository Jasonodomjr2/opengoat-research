#include "gbase.hpp"
struct Work{
  ll nseed=0,piv=0,few=0,cap=0,cliques=0,other=0;
  int k,m,step;Seed p;
  int col[16],maxp=0;
  bool assign(int i,int top,const Seed&o){
      if(i==(int)o.size())return true;
      for(int t=0;t<=min(top,2);t++){
           int j=0;
           for(;j<i;j++)if(col[j]==t&&a[p[o[j]]][p[o[i]]])break;
           if(j<i)continue;
           col[i]=t;if(assign(i+1,top+(t==top),o))return true;
      }
      return false;
  }
  void paint(Seed o){cout<<" P "<<o.size();for(int i:o)cout<<' '<<(p.size()-1-i);}
  int clique(){
      int n=p.size();
      for(int i=0;i<n;i++)if(p[i]>=120)
      for(int j=0;j<i;j++)if(p[j]>=120&&a[p[j]][p[i]])
      for(int k=0;k<j;k++)if(p[k]>=120&&a[p[k]][p[i]]&&a[p[k]][p[j]])
      for(int r=0;r<k;r++)if(p[r]>=120&&a[p[r]][p[i]]&&a[p[r]][p[j]]&&a[p[r]][p[k]]){paint({i,j,k,r});return 1;}
      return 0;
  }
  int band=0; ll nf=0,nfc=0;
  bool cover(const Seed& c,int n,int t,int stopat){
    if(!band||stopat<=1||n>40)return false;
    Seed s(c.begin(),c.begin()+n);
    __uint128_t packed=0;
    for(int l=0;l<min(11,stopat-1);l++){
       int h[1500]={},best=1,index=-1;
       for(int i:s){
          for(M x=mat[i];x;x&=x-1)for(M y=x&(x-1);y;y&=y-1){
              int ind=__builtin_ctzll(x)+38*__builtin_ctzll(y);
              if(++h[ind]>best)best=h[ind],index=ind;
          }
       }
       if(index<0)return false;
       M z=(1ULL<<(index%38))|(1ULL<<(index/38));
       s.erase(remove_if(s.begin(),s.end(),[&](int i){return (mat[i]&z)==z;}),s.end());
       packed=(packed<<11)+index;
       if((int)s.size()+l+1<stopat){
           string ans;while(packed)ans=char('0'+packed%10)+ans,packed/=10;
           cout<<" B "<<(t+1)<<" "<<(l+1)<<" "<<ans;nf++;nfc+=l+1;return true;
       }
    }
    return false;
  }
  void rec(const Seed& c,int b){
    int rem=m-p.size();
    if((int)c.size()<rem){few++;cout<<" F";return;}
    int tot=0;for(int i=0;i<rem;i++)tot+=cost[c[i]];
    if(tot>b){cap++;cout<<" L "<<cost[c[rem-1]];return;}
    if(p.size()>=4&&clique()){cliques++;return;}
    if(!rem){
       Seed o;for(int i=0;i<(int)p.size();i++)if(p[i]>=120)o.push_back(i);
       for(int i=0;i<(int)o.size();i++){
           int best=0,y=i;
           for(int j=i;j<(int)o.size();j++){
              int cnt=0;for(int l=0;l<(int)o.size();l++)if(j!=l&&a[p[o[j]]][p[o[l]]])cnt+=l<i?100:1;
              if(cnt>best)best=cnt,y=j;
           }
           swap(o[i],o[y]);
       }
       if(assign(0,0,o)){cerr<<"Found witness! ";for(int x:p)cerr<<x<<" ";cerr<<endl;abort();}
       for(int i=o.size()-1;i>=0;i--){Seed q=o;q.erase(q.begin()+i);if(!assign(0,0,q))o=q;}
       paint(o);other++;return;
    }
    int low=cost[c[0]];
    if(band){
       int sum=0;
       for(int t=low;t<=cost[c[rem-1]];t++){
           int stop=rem*(t+1)-b-sum;
           int upper=0;
           for(int i:c)if(cost[i]<=t)upper++;else break;
           if(cover(c,upper,t,stop))return;
           sum+=upper;
       }
    }
    int x=c[0],best=1<<30;
    for(int i:c) {
       if(cost[i]>low)break;
       int s=0;for(int y:c)if(a[i][y]<=1)s+=cost[y]==low?2000:1;
       if(s<best)best=s,x=i;
    }
    piv++;
    Seed r,no;for(int i:c){if(a[x][i]<=1)r.push_back(i);if(i!=x)no.push_back(i);}
    cout<<" S "<<x<<" "<<cost[x]*step;
    p.push_back(x);rec(r,b-cost[x]*step);p.pop_back();
    rec(no,b);
  }
  void run(Seed d){
     nseed++;
     k=d.size();m=18-k;
     Seed cand;
     for(int i=0;i<N;i++){
        int c=0; bool ok=true;
        for(int x:d){if(a[x][i]>1){ok=false;break;}c+=!a[x][i];}
        if(ok)cand.push_back(i),cost[i]=c;
     }
     stable_sort(cand.begin(),cand.end(),[](int x,int y){return cost[x]<cost[y];});
     int old=piv;
     rec(cand,3);maxp=max(maxp,int(piv-old));
  }
  void show(){cerr<<"seed "<<nseed<<" piv "<<piv<<" maxp "<<maxp<<" few "<<few<<" cap "<<cap<<" clique "<<cliques<<" other "<<other<<" bands "<<nf<<" pairs "<<nfc<<endl;}
};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);
 init();
 ifstream f("gridStages.txt");
 string line;
 map<int,Work> m;
 while(getline(f,line))if(line[0]=='S'){
   istringstream in(line);
   char c;int x,y,z,i;in>>c>>x>>y>>z>>i;
   if(x+y+z<5)continue;
   Seed s(x+y+z);for(auto&v:s)in>>v;
   int n=x*100+y*10+z;
   auto& w=m[n];w.band=atoi(argv[1]);w.step=atoi(argv[2]);
   cout<<n<<" "<<i;w.run(s);cout<<"\n";
 }
 for(auto&[n,w]:m)cerr<<n<<" ",w.show();
}

