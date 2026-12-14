// Artificial allowed-pair graph testing just the suffix algorithm.
// It is not a 46-point packing or a valid 20-row prefix.
#define main complete_main
#include "complete.cpp"
#undef main

int main() {
    // Three families of six rows on 38 points. Take the rows, columns
    // and symbols of the cyclic Latin square of order 6. Replace the four
    // cells (i,i) for i in {0,1,3,4} by six points of degree two.
    const int test[18][6]={
      {4,15,16,20,27,32},{2,5,7,11,24,33},{9,10,12,23,29,31},
      {1,3,13,22,26,34},{0,6,14,19,21,35},{8,17,18,25,28,30},
      {3,7,17,21,31,32},{13,18,19,20,23,33},{0,5,10,15,25,26},
      {4,6,8,11,29,36},{2,12,16,22,30,37},{1,9,14,24,27,28},
      {0,12,18,24,34,36},{6,7,9,20,22,25},{1,8,15,31,35,37},
      {3,4,5,14,23,30},{10,11,13,16,21,28},{2,17,19,26,27,29}};
    Problem p{};
    for (const auto& c:test) for (int x:c) {
        p.need[x]++;
        for (int y:c) if (x!=y) p.adj[x]|=bit(y);
    }
    require(p.pairsPossible(),"positive local test failed");
    Problem bad=p;
    p.prepare();
    require(p.complete(),"positive full test failed");
    // Remove an indispensable point's edges.
    bad.adj[32]=0;
    for (Mask& m:bad.adj) m&=~bit(32);
    require(!bad.pairsPossible(),"negative local test failed");
    bad.prepare();
    require(!bad.complete(),"negative full test failed");
    std::cout << "synthetic positive and negative suffix tests passed\n";
}
