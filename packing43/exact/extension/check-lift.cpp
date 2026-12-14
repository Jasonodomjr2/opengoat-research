#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
#include "lift.hpp"

// Standalone lift checker. The input rows are strings of seven digits 0..5.
// Passing 32 instead of 33 recovers a known positive control.
int main(int argc,char** argv){
    int m=argc==2?stoi(argv[1]):33;
    if(m!=32&&m!=33)return 2;
    Lift a;
    int n=0;
    string row;
    while(cin>>row){
        if(n>=23||row.size()!=7||row.find_first_not_of("012345")!=string::npos)return 2;
        for(int j=0;j<7;j++)a.line[n]|=Lift::bit(6*j+row[j]-'0');
        for(int i=0;i<n;i++)if(popcount(a.line[n]&a.line[i])>1)return 2;
        n++;
    }
    if(n<21)return 2;
    a.init(n,m-6-n,0,false);
    if(!a.run()){
        cout<<"none\n";return 0;
    }
    auto print=[](U v){
        for(;v;v&=v-1)cout<<countr_zero(v)<<' ';
        cout<<'\n';
    };
    for(int i=0;i<7;i++)if(i!=a.omit)print(Lift::col(i)|Lift::bit(42));
    for(int i=0;i<n;i++)print(a.line[i]);
    for(int i=0;i<a.target;i++)print(a.choice[i]);
    return 0;
}
