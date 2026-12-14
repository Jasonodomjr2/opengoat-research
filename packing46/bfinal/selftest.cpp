#include "finish.hpp"
#include <cassert>
#include <iostream>
#include <random>
using namespace bfinal;

// Artificial test graphs exercise the suffix code, not a full packing.
static void selection_test() {
    Problem p;
    // Lines over F7 with slopes 1,2,3, removing entries of ordinate 6.
    // Five lines of each slope meet the suffix constraints by construction.
    for (int u=0;u<15;u++) {
        int tag=u/5;
        Mask m=0;
        for (int g=0;g<7;g++) {
            int y=((tag+1)*g+u%5)%7;
            if (y<6) m|=bit(6*g+y);
        }
        assert(card(m)==6);
        p.slots[u].tag=tag;
        p.slots[u].options={m};
        for (Mask w=m;w;) p.demand[take(w)]++;
    }
    auto good = p.slots[0].options;
    p.slots[0].options.insert(p.slots[0].options.begin(),p.slots[1].options.front());
    assert(p.search()); // backtrack over the bad first option
    assert(p.chosen[0]==good.front());
    p.slots[0].options=p.slots[1].options;
    assert(!p.search());
    p.slots[0].options=good;
    p.slots[13].options=p.slots[0].options;
    assert(!p.search());
    p.slots[13].options.clear();
    assert(!p.search());
}

static bool slow(const Rows *s,Mask pool,int need,Rows used) {
    if (need==0) return true;
    while (pool) {
        int x=take(pool);
        if (!(s[x]&used) && slow(s,pool&~group(x/6),need-1,used|s[x])) return true;
    }
    return false;
}
static void local_test() {
    std::mt19937 gen(156);
    int neg=0,pos=0;
    for (int trial=0;trial<3000;trial++) {
        Rows s[42]{};
        Mask pool=0,sets[6]{};
        for (int j=0;j<6;j++) {
            int n=gen()%3;
            if (trial%2==0) n=2;
            for (int l=0;l<n;l++) {
                int x=j*6+l;
                sets[j]|=bit(x);
                for (int k=0;k<3;k++) s[x]|=Rows(1)<<(gen()%21);
            }
            pool|=sets[j];
        }
        bool ok=select_disjoint(s,sets,6,1,0);
        assert(slow(s,pool,5,0)==ok);
        if (ok) pos++; else neg++;
    }
    assert(pos && neg);
}

static void clique_test() {
    Problem p;
    for (int i=0;i<12;i++) p.adjacent[i]=((bit(12)-1)^bit(i));
    std::vector<Mask> options;
    p.cliques(6,bit(12)-1,0,options);
    assert(options.size()==924);
    for (int i=0;i<12;i++) p.adjacent[i]&=~group(i/6);
    options.clear();
    p.cliques(3,bit(12)-1,0,options);
    assert(options.empty());
}
int main() {
    selection_test(); local_test(); clique_test();
    std::cout<<"Synthetic positive and negative tests passed.\n";
}
