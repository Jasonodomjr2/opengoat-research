#include<bits/stdc++.h>
using namespace std;
using Seed=vector<int>;
using ll=long long;
using Row=array<int,6>;
using M=uint64_t;
const int N=2160;
Row words[4051];unsigned char a[N][N];M mat[N];int cost[N];
map<Row,int> idx;
M bit(int i,int j){return 1ULL<<(6*i+j);}
M U=1ULL<<36,V=1ULL<<37;
void init(){
   ifstream f("../words.csv");
   int x=720;
   for(int i=0;i<4051;i++){
     string s;f>>s;for(int j=0;j<6;j++)words[i][j]=s[j]-48;
     auto r=words[i];int n=count(r.begin(),r.end(),0);
     if(n==1){
       M m=0;for(int j=0;j<6;j++)m|=(j==0&&r[j]==0)?U|V:bit(j,r[j]);
       mat[i]=m;idx[r]=i;if(i<120){mat[1920+i]=m^U;M t=U;for(int j=1;j<6;j++)t|=bit(r[j],j);mat[2040+i]=t;}
     }else if(n==2&&r[0]==0){
       M m=V,t=U;for(int j=1;j<6;j++)m|=bit(j,r[j]),t|=bit(r[j],j);
       mat[x]=m;mat[600+x]=t;idx[r]=x++;
     }
   }
   assert(x==1320);
   for(int i=0;i<N;i++)for(int j=0;j<N;j++)a[i][j]=__builtin_popcountll(mat[i]&mat[j]);
}
bool fits(const Seed&d,int i,int cap=0){for(int j:d)if(a[i][j]>cap)return false;return true;}
