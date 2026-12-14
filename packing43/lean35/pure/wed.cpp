#include "base.cpp"
#include <cassert>
struct Wedges{
   vector<pair<int,int>> edges;
   vector<unsigned long long> adj;
   int m=0; long long calls=0;
   Seed witness;
   bool search(unsigned long long mask,int want){
      calls++;
      if(want<=0)return true;
      if(__builtin_popcountll(mask)<want*2)return false;
      int k=-1,qmin=100;
      for(auto b=mask;b;b&=b-1){
         int i=__builtin_ctzll(b),d=__builtin_popcountll(adj[i]&mask);
         if(d<qmin){qmin=d;k=i;if(qmin<=1)break;}
      }
      mask^=1ULL<<k;
      for(auto b=adj[k]&mask;b;b&=b-1){
         int j=__builtin_ctzll(b);
         if(search(mask^(1ULL<<j),want-1)){witness.push_back(k);witness.push_back(j);return true;}
         if(qmin<=1)return false;
      }
      return search(mask,want);
   }
   bool operator()(const Seed& p,int want){
       edges.clear();adj.clear();witness.clear();m=0;
       for(int i=0;i<(int)p.size();i++)for(int j=0;j<i;j++)if(!a[p[i]][p[j]])edges.push_back({i,j});
       m=edges.size();assert(m<63);
       if(m<2*want)return false;
       adj.resize(m,0);
       for(int k=0;k<m;k++){
          auto [i,j]=edges[k];
          for(int l=0;l<k;l++){
             auto [s,t]=edges[l];
             if((i==s&&a[p[j]][p[t]])||(i==t&&a[p[j]][p[s]])||(j==s&&a[p[i]][p[t]])||(j==t&&a[p[i]][p[s]]))
             adj[k]|=1ULL<<l,adj[l]|=1ULL<<k;
          }
       }
       return search((1ULL<<m)-1,want);
   }
};
Wedges wed;

