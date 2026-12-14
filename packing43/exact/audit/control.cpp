// Read 27 blocks on 43 points, with point 3 already on six blocks.
// Look for five additional blocks without checking noncentral degrees.
#include <cassert>
#include "independent.hpp"
int main() {
    Lift test;
    for(int i=0;i<43;i++)test.allowed[i]=allpts^(Set{1}<<i);
    for(int i=0;i<27;i++){
        Set b=0;
        for(int j=0;j<7;j++){
            int p;
            if(!(cin>>p)||p<0||p>=43)return 2;
            b|=Set{1}<<p;
        }
        if(!test.add(b))return 3;
    }
    test.gen(0,7,allpts^(Set{1}<<3));
    if(!test.solve(5,test.candidates))return 4;
    for(Set b:test.result){
        if(!test.add(b))return 5;
        for(int i=0;i<43;i++)if((b>>i)&1)cout<<i<<" ";
        cout<<"\n";
    }
}
