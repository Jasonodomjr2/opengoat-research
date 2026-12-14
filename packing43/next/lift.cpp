// Test a given 21 x 7 hexary packing array against all seven choices
// of the unused group. With --pairs, test every 21-row subset of 23 rows.
// Input: one seven-digit row on each line, symbols 0,...,5.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Set=uint64_t;
constexpr Set allpts=(Set{1}<<43)-1;
struct Lift {
    vector<Set> base, candidates, result;
    Set allowed[43];
    long long nodes=0;
    bool add(Set b) {
        if(popcount(b)!=7) return false;
        for(Set a:base) if(popcount(a&b)>1)return false;
        base.push_back(b);
        for(int i=0;i<43;i++) if((b>>i)&1) allowed[i]&=~b;
        return true;
    }
    // A seven-clique in this graph has no point pair used in the base.
    void gen(Set b,int remaining,Set pool){
        if(!remaining){candidates.push_back(b);return;}
        while(popcount(pool)>=remaining){
            int i=countr_zero(pool);pool&=pool-1;
            gen(b|(Set{1}<<i),remaining-1,pool&allowed[i]);
        }
    }
    bool solve(int need,const vector<Set>&pool){
        nodes++;
        if(!need)return true;
        for(size_t i=0;i+need<=pool.size();i++){
            vector<Set> next;
            for(size_t j=i+1;j<pool.size();j++)
                if(popcount(pool[i]&pool[j])<=1)next.push_back(pool[j]);
            if(solve(need-1,next)){result.push_back(pool[i]);return true;}
        }
        return false;
    }
    void run(const vector<Set>&rows,int first,int second,int omit){
        for(int i=0;i<43;i++)allowed[i]=allpts^(Set{1}<<i);
        for(int g=0;g<7;g++) if(g!=omit)
            if(!add((Set{63}<<(6*g))|(Set{1}<<42)))exit(3);
        for(int i=0;i<int(rows.size());i++)if(i!=first&&i!=second)
            if(!add(rows[i]))exit(3);
        // The center 42 already has all six incident blocks.
        gen(0,7,allpts^(Set{1}<<42));
        bool hit=solve(6,candidates);
        cout<<first+1<<','<<second+1<<','<<omit+1<<','<<candidates.size()<<','<<nodes<<','<<hit<<'\n';
        if(hit){
            for(Set b:result)if(!add(b))exit(3);
            cerr<<"Found a lift. Check these 0-based blocks independently.\n";
            for(Set b:base){for(int i=0;i<43;i++)if((b>>i)&1)cerr<<i<<' ';cerr<<'\n';}
            exit(1);
        }
    }
};
int main(int argc,char**argv){
    bool pairs=argc==2&&string(argv[1])=="--pairs";
    if(argc>1&&!pairs)return 2;
    string s;vector<Set> rows;
    while(cin>>s){
        if(s.size()!=7||s.find_first_not_of("012345")!=string::npos)return 2;
        Set row=0;
        for(int g=0;g<7;g++)row|=Set{1}<<(6*g+s[g]-'0');
        for(Set b:rows)if(popcount(b&row)>1)return 2;
        rows.push_back(row);
    }
    if(rows.size()!=(pairs?23:21))return 2;
    cout<<"removed1,removed2,unused_group,candidates,nodes,lift\n";
    if(pairs){
        for(int a=0;a<23;a++)for(int b=a+1;b<23;b++)for(int g=0;g<7;g++)
            Lift{}.run(rows,a,b,g);
    }else for(int g=0;g<7;g++)Lift{}.run(rows,-1,-1,g);
}
