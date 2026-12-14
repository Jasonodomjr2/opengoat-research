// Audit the triangle lemma by constructing all 18 lines explicitly.
// No normalizations, no partial transversals, no external data.
// g++ -O3 -std=c++17 geometry.cpp -o geometry
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using M = uint64_t;
using Set = __uint128_t; // up to 128 graph vertices
M bit(int i) { return M(1)<<i; }
int sizeM(M v) { return __builtin_popcountll(v); }
void check(bool ok) { if (!ok) throw runtime_error("audit failure"); }

int L[5][5],rows[5],cols[5];
M line[18],hit[43];
vector<M> extra;
Set edge[128];
uint64_t total[7], squares, n75, n79;
int largest;

// Hit the first uncovered line once, excluding all three centers.
// Each exact cover has a unique choice of point at each step.
void cover(M used, M chosen, int n) {
    M unseen=((1<<18)-1)^used;
    if (!unseen) {
        if (n==7) extra.push_back(chosen);
        return;
    }
    if (n==7) return;
    M avail=line[__builtin_ctzll(unseen)] & ~M(7);
    while (avail) {
        int i=__builtin_ctzll(avail);
        avail &= avail-1;
        if (!(hit[i]&used)) cover(used|hit[i],chosen|bit(i),n+1);
    }
}

// Count every compatible family up to six once, in increasing order.
void cliques(Set pool, int n) {
    ++total[n];
    largest=max(largest,n);
    check(n<6);
    while(pool) {
        int i=M(pool)?__builtin_ctzll(M(pool)):64+__builtin_ctzll(M(pool>>64));
        pool &= pool-1;
        cliques(pool&edge[i],n+1);
    }
}
void process() {
    ++squares;
    // Centers 0,1,2. Line a is opposite center a. Each of its five
    // markers indexes one line through a. The 25 grid points start at 18.
    for(int a=0;a<3;a++) {
        line[a]=7^bit(a);
        for(int i=0;i<5;i++) {
            int marker=3+5*a+i;
            line[a]|=bit(marker);
            line[marker]=bit(a)|bit(marker);
        }
    }
    for(int r=0;r<5;r++) for(int c=0;c<5;c++) {
        M cell=bit(18+5*r+c);
        line[3+r]|=cell;
        line[8+c]|=cell;
        line[13+L[r][c]]|=cell;
    }
    fill(hit,hit+43,0);
    for(int i=0;i<18;i++) {
        check(sizeM(line[i])==7);
        for(int j=0;j<i;j++) check(sizeM(line[i]&line[j])==1);
        for(int x=0;x<43;x++) if(line[i]&bit(x)) hit[x]|=bit(i);
    }
    extra.clear();
    cover(0,0,0);
    int m=extra.size();
    check(m==75 || m==79);
    if(m==75) ++n75; else ++n79;
    for(int i=0;i<m;i++) {
        check(sizeM(extra[i])==7);
        for(M b:line) check(sizeM(b&extra[i])==1);
        edge[i]=0;
        for(int j=i+1;j<m;j++)
            if(sizeM(extra[i]&extra[j])==1) edge[i]|=Set(1)<<j;
    }
    largest=0;
    cliques((Set(1)<<m)-1,0);
    check(largest==5);
}
void fill_square(int pos) {
    if(pos==25) {process();return;}
    int r=pos/5,c=pos%5;
    for(int k=0;k<5;k++) {
        int flag=1<<k;
        if((rows[r]|cols[c])&flag) continue;
        L[r][c]=k;
        rows[r]|=flag; cols[c]|=flag;
        fill_square(pos+1);
        rows[r]^=flag; cols[c]^=flag;
    }
}
int main() {
    fill_square(0);
    cout<<"All labelled Latin squares: "<<squares<<"\n75 candidates: "<<n75
        <<"\n79 candidates: "<<n79<<"\n";
    for(int i=0;i<=6;i++) cout<<i<<" extra lines: "<<total[i]<<"\n";
    check(squares==161280 && n75==17280 && n79==144000);
    cout<<"PASS. Every square admits five extra lines and none admits six.\n";
}
