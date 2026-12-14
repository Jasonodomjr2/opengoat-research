// A V column colors the twenty rows with six colors. In row group g it
// uses all colors except g. Among the two colors used four times, require
// 4 before 5 in the first group. Thus each partition is represented once.
// Each pair of group choices gives four edges, indexed among 15 permitted
// edges. The six pair masks fit together in 90 bits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
using namespace std;
using U = __uint128_t;
using C = array<long long,3>;
struct Word {int x[6];}; // color to row index, local to group
Word W[4][120];
U assignAt[4][6][5];
U normal;
inline int take(U &v){
    int i=(uint64_t)v ? __builtin_ctzll((uint64_t)v) : (64+__builtin_ctzll(v>>64));
    v &= v-1;
    return i;
}
void init(){
    for (int g=0;g<4;++g){
        int i=0;
        array<int,5> p={0,1,2,3,4};
        do{
            for(int c=0,k=0;c<6;++c)if(c!=g){
                int t=p[k++];
                W[g][i].x[c]=t;
                assignAt[g][c][t]|=U(1)<<i;
            }
            if(g==0 && W[g][i].x[4]<W[g][i].x[5])normal|=U(1)<<i;
            ++i;
        }while(next_permutation(p.begin(),p.end()));
        assert(i==120);
    }
}
using Col=array<int,4>;
struct Check{
    int P[4][4][5];
    U allow[4][4][120]; // allowed indices in the later group
    int edge[4][4][5][5];
    inline U link(int g,int h,int i,int j) const{
        U m=0;
        for(int c=0;c<6;++c)if(c!=g && c!=h){
            int k=edge[g][h][W[g][i].x[c]][W[h][j].x[c]];
            assert(k>=0);
            m |= U(1)<<k;
        }
        return m;
    }
    C run(const string &code,vector<string> &rows){
        assert(code.size()==25);
        int groups[5][2]={{1,3},{2,1},{3,2},{2,0},{3,0}};
        for(int g=0;g<4;++g)for(int h=0;h<4;++h)
            for(int x=0;x<5;++x)P[g][h][x]=x;
        for(int k=0;k<5;++k){
            int mask=0;
            for(int x=0;x<5;++x){
                int y=code[5*k+x]-'0';
                assert(0<=y && y<5); mask|=1<<y;
                P[groups[k][0]][groups[k][1]][x]=y;
            }
            assert(mask==31);
        }
        int edges=0;
        for(int g=0;g<4;++g)for(int h=g+1;h<4;++h){
            U can[6][5]={};
            for(int x=0;x<5;++x){
                int cnt=0;
                for(int y=0;y<5;++y){
                    int clash=0;
                    for(int j=0;j<4;++j)if(j!=g&&j!=h)
                        clash+=P[g][j][x]==P[h][j][y];
                    assert(clash<=1);
                    edge[g][h][x][y]=clash?-1:edges++;
                    if(!clash){
                        ++cnt;
                        for(int c=0;c<6;++c)can[c][x]|=assignAt[h][c][y];
                    }
                }
                assert(cnt==3);
            }
            for(int i=0;i<120;++i){
                U choices=~U(0);
                for(int c=0;c<6;++c)if(c!=g && c!=h)
                    choices &= can[c][W[g][i].x[c]];
                allow[g][h][i]=choices;
            }
        }
        assert(edges==90);
        vector<U> a;
        vector<Col> columns;
        for(U I=normal;I;){
            int i=take(I);
            for(U J=allow[0][1][i];J;){
                int j=take(J);
                U M=allow[0][3][i]&allow[1][3][j];
                if(!M)continue;
                U ab=link(0,1,i,j);
                for(U K=allow[0][2][i]&allow[1][2][j];K;){
                    int k=take(K);
                    U L=M&allow[2][3][k];
                    if(!L)continue;
                    U abc=ab|link(0,2,i,k)|link(1,2,j,k);
                    while(L){
                        int l=take(L);
                        U m=abc|link(0,3,i,l)|link(1,3,j,l)|link(2,3,k,l);
                        a.push_back(m); columns.push_back({i,j,k,l});
                    }
                }
            }
        }
        C z={(long long)a.size(),0,0};
        vector<size_t> other;
        for(size_t i=0;i<a.size();++i){
            other.clear();
            for(size_t j=0;j<i;++j)if(!(a[i]&a[j])){
                ++z[1];
                for(size_t k:other)if(!(a[k]&a[j])){
                    ++z[2];
                    string s;
                    for(int g=0;g<4;++g)for(int x=0;x<5;++x){
                        for(int h=0;h<4;++h)if(g!=h){
                            if(!s.empty())s+=' ';
                            s+=char('0'+P[g][h][x]);
                        }
                        for(size_t u:{k,j,i}){
                            auto &w=W[g][columns[u][g]];
                            for(int c=0;c<6;++c)if(c!=g && w.x[c]==x){
                                s+=' ';s+=char('0'+c);
                            }
                        }
                    }
                    rows.push_back(s);
                }
                other.push_back(j);
            }
        }
        return z;
    }
};
int main(int argc, char **argv){
    assert(argc==2);
    ofstream report(argv[1]);
    assert(report.good());
    init();
    string s;
    vector<string> keys;
    while(cin>>s)keys.push_back(s);
    vector<C> count(keys.size());
    vector<vector<string>> rows(keys.size());
    #pragma omp parallel for schedule(dynamic,8)
    for(int i=0;i<int(keys.size());++i)count[i]=Check().run(keys[i],rows[i]);
    C sum={},mx={},nonzero={};
    for(int i=0;i<int(keys.size());++i){
        for(auto &s:rows[i])cout<<s<<'\n';
        report<<keys[i];
        for(int j=0;j<3;++j){
            long long t=count[i][j];
            report<<' '<<t;
            sum[j]+=t;
            mx[j]=max(mx[j],t);
            nonzero[j]+=t>0;
        }
        report<<'\n';
    }
    cerr<<"cores "<<keys.size()<<'\n';
    for(int j=0;j<3;++j)
        cerr<<j+1<<" columns: total "<<sum[j]<<", max "<<mx[j]<<", cores with at least one "<<nonzero[j]<<'\n';
}
