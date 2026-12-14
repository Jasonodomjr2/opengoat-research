// Jasonodomjr2 with ChatGPT, exploratory verification for Next23.md.
// Standalone C++17. This is software evidence, outside the Lean kernel.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;

using Row = array<int,6>;
using Seed = vector<int>;
vector<Row> words;
array<int,46656> indexOf;
int key(Row w) {
    int h=0;
    for(int a:w) h=h*6+a;
    return h;
}
int agreements(int x, int y) {
    int a=0;
    for(int i=0;i<6;i++) a+=words[x][i]==words[y][i];
    return a;
}
void populate() {
    Row p{0,1,2,3,4,5};
    do words.push_back(p); while(next_permutation(p.begin(),p.end()));
    for(int u=0;u<46656;u++) {
        Row w{}, count{};
        int t=u;
        for(int &a:w) {a=t%6; ++count[a]; t/=6;}
        if(count[0]>=2 && *max_element(count.begin()+1,count.end())<=1) words.push_back(w);
    }
    indexOf.fill(-1);
    for(int i=0;i<int(words.size());i++) indexOf[key(words[i])]=i;
}

// The distinguished permutation becomes the identity. Permute positions
// by i -> f(r(i)), and symbols by f. Keep zero fixed in the five case.
void markOrbit(const Seed& d, bool spare, set<Seed>& seen) {
    for(int ri:d) if(ri<720) {
        const Row& r=words[ri];
        for(int k=0;k<720;k++) {
            const Row& f=words[k];
            if(spare && f[0]!=0) continue;
            Seed e;
            for(int x:d) {
                Row w{};
                for(int i=0;i<6;i++) w[f[r[i]]]=f[words[x][i]];
                int j=indexOf[key(w)];
                if(j<0) throw logic_error("invalid relabeling");
                e.push_back(j);
            }
            sort(e.begin(),e.end());
            seen.insert(e);
        }
    }
}
bool fits(const Seed& d,int x,int cap) {
    for(int y:d) if(agreements(x,y)>cap) return false;
    return true;
}
#include <cstdint>
#include <map>
#include <numeric>
#include <fstream>
using ll=long long;
unsigned char a[720][720];
using Sets=vector<Seed>; Sets levels[7];
void init() {
 populate();
 for(int i=0;i<720;i++)for(int j=0;j<720;j++)a[i][j]=agreements(i,j);
 levels[1].push_back({0});
 for(int k=2;k<=6;k++){
   set<Seed> seen;
   for(auto s:levels[k-1])for(int i=0;i<720;i++)if(fits(s,i,0)){
       Seed e=s; e.push_back(i);sort(e.begin(),e.end());if(seen.count(e))continue;
       markOrbit(e,false,seen);levels[k].push_back(e);
   }
 }
}
int cost[720];
Seed cand(Seed d) {
  Seed res;
  for(int i=0;i<720;i++)if(fits(d,i,1)){
      res.push_back(i);cost[i]=0;for(int j:d)cost[i]+=!a[i][j];
  }
  stable_sort(res.begin(),res.end(),[](int x,int y){return cost[x]<cost[y];});
  return res;
}
