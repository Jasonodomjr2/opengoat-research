#include "gbase.hpp"
using K=array<int,3>;
map<K,vector<Seed>> all;
int table[120][120][N];
vector<Row> rep(N);
int type(int j){return j<720?0:((j<1320||j>=1920&&j<2040)?1:2);}
void setup(){
 init();
 ofstream rows("gridRows.txt");
 map<pair<int,Row>,int> wh;
 for(auto [r,i]:idx){
     rep[i]=r;
     if(i<120)rep[1920+i]=rep[2040+i]=r;
     if(i>=720)rep[i+600]=r;
 }
 for(int i=0;i<N;i++){
   assert(!(i<720&&rep[i]!=words[i]));
   rows<<i<<" "<<type(i);for(int x:rep[i])rows<<" "<<x;rows<<"\n";
   wh[{type(i),rep[i]}]=i;
 }
 for(int f=0;f<120;f++)for(int p=0;p<120;p++)for(int j=0;j<N;j++){
    Row s{};
    int tau=type(j);for(int i=0;i<6;i++)s[words[tau==2?f:p][i]]=words[tau==2?p:f][rep[j][i]];
    table[f][p][j]=wh.at({tau,s});
 }
}
map<K,map<Seed,int>> lookup;
array<vector<pair<int,int>>,720> moves;
ofstream out("gridStages.txt");
void make(K c){
    int t=c[2]?2:c[1]?1:0;
    K prev=c;prev[t]--;
    int count=0;
    for(int h=0;h<(int)all[prev].size();h++){
        const Seed& d=all[prev][h];
        for(int i=120;i<N;i++)if(type(i)==t&&fits(d,i)){
           Seed e=d;e.push_back(i);Seed best(e.size(),10000);
           int f0=-1,p0=-1;
           for(int r:e)if(type(r)==0)for(auto [f,p]:moves[r]){
              Seed s;for(int x:e)s.push_back(table[f][p][x]);
              sort(s.begin(),s.begin()+c[0]);
              if(s<best)best=s,f0=f,p0=p;
           }
           assert(f0>=0);
           int idx=all[c].size();
           auto [it,added]=lookup[c].emplace(best,idx);
           if(added){
              all[c].push_back(best);
              out<<"S "<<c[0]<<" "<<c[1]<<" "<<c[2]<<" "<<idx;for(int x:best)out<<" "<<x;out<<"\n";
           }
           out<<"T "<<prev[0]<<" "<<prev[1]<<" "<<prev[2]<<" "<<h<<" "<<t<<" "<<i<<" "<<it->second<<" "<<f0<<" "<<p0<<"\n";
           count++;
        }
    }
    cout<<c[0]<<c[1]<<c[2]<<" "<<all[c].size()<<" maps "<<count<<endl;
}
int main(){
 setup();
 for(int i=120;i<720;i++)for(int f=0;f<120;f++)for(int p=0;p<120;p++)if(table[f][p][i]==120)moves[i].push_back({f,p});
 all[{0,0,0}].push_back({});
 out<<"S 0 0 0 0\n";
 for(int k=1;k<=6;k++)make({k,0,0});
 for(int k=3;k<=5;k++){
   make({k,1,0});
   if(k>=4)make({k,0,1});
   if(k<=4)make({k,1,1});
 }
}
