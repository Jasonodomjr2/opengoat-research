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
vector<Seed> seeds(bool spare) {
    vector<Seed> ans;
    set<Seed> seen4,seen5;
    for(int a=1;a<720;a++) if(!agreements(0,a))
    for(int b=a+1;b<720;b++) if(!agreements(0,b) && !agreements(a,b))
    for(int c=b+1;c<720;c++) if(!agreements(0,c) && !agreements(a,c) && !agreements(b,c)) {
        Seed d{0,a,b,c};
        if(seen4.count(d)) continue;
        markOrbit(d,spare,seen4);
        if(!spare) {ans.push_back(d); continue;}
        for(int t=0;t<int(words.size());t++) if(fits(d,t,0)) {
            Seed e=d; e.push_back(t); sort(e.begin(),e.end());
            if(seen5.count(e)) continue;
            markOrbit(e,true,seen5);
            ans.push_back(e);
        }
    }
    return ans;
}

// Maximum number of pairwise deranged neighbors that can share a label.
int clique(unsigned mask, const array<unsigned,17>& adjacent) {
    if(!mask) return 0;
    int i=0;
    while(!(mask&(1u<<i))) ++i;
    mask^=1u<<i;
    return max(clique(mask,adjacent), 1+clique(mask&adjacent[i],adjacent));
}
int leaves, minimum;
void terminal(const Seed& rows, int used) {
    ++leaves;
    array<unsigned,17> adjacent{};
    int bound=2*used;
    const int n=rows.size();
    if(n>17) throw logic_error("terminal length");
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(!agreements(rows[i],rows[j])) {
        adjacent[i]|=1u<<j;
        ++bound;
    }
    for(int i=0;i<n;i++) bound-=clique(adjacent[i],adjacent);
    minimum=min(minimum,bound);
    if(bound<=22) throw logic_error("unresolved terminal");
}

// Six marks. Color the compatibility graph greedily. Every color class
// consists of mutually incompatible words. Prefixes use at most color[i] colors.
void six(Seed& chosen, Seed remaining) {
    int need=17-int(chosen.size());
    if(need==0) {terminal(chosen,0); return;}
    if(int(remaining.size())<need) return;
    Seed order, color;
    int k=0;
    while(!remaining.empty()) {
        ++k;
        Seed next;
        int first=order.size();
        for(int v:remaining) {
            bool ok=true;
            for(int j=first;j<int(order.size());j++) if(agreements(v,order[j])<2) {ok=false; break;}
            if(ok) {order.push_back(v); color.push_back(k);}
            else next.push_back(v);
        }
        remaining.swap(next);
    }
    for(int i=int(order.size())-1;i>=0 && color[i]>=need;i--) {
        int v=order[i];
        Seed next;
        for(int j=0;j<i;j++) if(agreements(v,order[j])<2) next.push_back(order[j]);
        chosen.push_back(v);
        six(chosen,next);
        chosen.pop_back();
    }
}

// Two fives. The candidates are sorted by increasing charge.
// The cheapest remaining suffix completion gives a lower bound.
vector<int> charge;
int excess(int x) {return int(count(words[x].begin(),words[x].end(),0))-1;}
void five(Seed& chosen, const Seed& remaining, int used) {
    int need=13-int(chosen.size());
    if(need==0) {terminal(chosen,used); return;}
    int n=remaining.size();
    if(n<need) return;
    int optimistic=used;
    for(int j=0;j<need;j++) optimistic+=charge[remaining[j]];
    for(int i=0;i+need<=n && optimistic<=11;i++) {
        int v=remaining[i];
        if(i+need<n) optimistic+=charge[remaining[i+need]]-charge[v];
        Seed next;
        for(int j=i+1;j<n;j++) if(agreements(v,remaining[j])<2) next.push_back(remaining[j]);
        chosen.push_back(v);
        five(chosen,next,used+charge[v]);
        chosen.pop_back();
    }
}

int main() {
    populate();
    charge.resize(words.size());
    for(bool spare:{false,true}) {
        auto all=seeds(spare);
        leaves=0; minimum=1000;
        for(Seed d:all) {
            Seed cand;
            int n=spare?int(words.size()):720;
            for(int i=0;i<n;i++) if(fits(d,i,1)) cand.push_back(i);
            if(!spare) {six(d,cand); continue;}
            int used=0;
            for(int v:d) used+=excess(v);
            for(int v:cand) {
                charge[v]=excess(v);
                for(int w:d) charge[v]+=!agreements(v,w);
            }
            sort(cand.begin(),cand.end(),[](int a,int b){return charge[a]<charge[b];});
            Seed chosen;
            five(chosen,cand,used);
        }
        cout<<(spare?"5+5":"6+4")<<" seeds "<<all.size()<<" terminals "<<leaves
            <<" minimum directed bound "<<minimum<<endl;
    }
}

