// Determine all small changes to the given 32 blocks. Input: packing32.csv.
// A seven-set can be added once all its conflicting blocks are deleted.
// Each bit of a uint32_t names one of the 32 original blocks.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdlib>
using namespace std;
using Mask=uint32_t;
using Set=uint64_t;
constexpr int cutoff=8;
Mask incidence[43]{};
Set base[32]{};
uint64_t histogram[33]{};
struct Entry{Mask remove; Set points;};
vector<Entry> pool;
void list_sets(int first,int need,Set points,Mask once,Mask twice){
    if(!need){
        int t=popcount(twice);
        if(t==1 && base[countr_zero(twice)]==points)return;
        histogram[t]++;
        if(t<=cutoff)pool.push_back({twice,points});
        return;
    }
    for(int p=first;p<=43-need;p++){
        Mask m=incidence[p];
        list_sets(p+1,need-1,points|(Set{1}<<p),once|m,twice|(once&m));
    }
}
// Combinatorial number system, with positions and ranks starting at zero.
int C[33][33]{};
int rank_mask(Mask mask){
    int r=0,j=0;
    while(mask){ r+=C[countr_zero(mask)][++j]; mask&=mask-1; }
    return r;
}
vector<int> offsets, entries;
void supersets(Mask removed,Mask options,int left,int id,bool store){
    if(!left){
        int r=rank_mask(removed);
        if(store) entries[--offsets[r]]=id;
        else offsets[r]++;
        return;
    }
    while(popcount(options)>=left){
        Mask low=options & (0u-options);
        options ^= low;
        supersets(removed|low, options,left-1,id,store);
    }
}
// A clique of length k consists of k pairwise compatible new blocks.
bool clique(int need,const vector<int>& avail){
    if(!need)return true;
    for(int i=0;i+need<=int(avail.size());i++){
        vector<int> next;
        Set a=pool[avail[i]].points;
        for(int j=i+1;j<int(avail.size());j++)
            if(popcount(a & pool[avail[j]].points)<2) next.push_back(avail[j]);
        if(clique(need-1,next)){
            cerr<<"new block mask "<<a<<" conflicts "<<pool[avail[i]].remove<<'\n';
            return true;
        }
    }
    return false;
}
void test(int t){
    int n=C[32][t];
    offsets.assign(n+1,0);
    for(int pass=0;pass<2;pass++){
        for(int i=0;i<int(pool.size());i++){
            Mask mask=pool[i].remove;
            int left=t-popcount(mask);
            if(left>=0) supersets(mask,~mask,left,i,pass);
        }
        if(!pass){
            for(int i=1;i<=n;i++)offsets[i]+=offsets[i-1];
            entries.resize(offsets[n]);
        }
    }
    assert(offsets[0]==0);
    int max_avail=0, tested=0;
    for(int i=0;i<n;i++){
        int a=offsets[i],b=offsets[i+1];assert(a<=b);
        max_avail=max(max_avail,b-a);
        if(b-a<=t)continue;
        tested++;
        vector<int> list(entries.begin()+a,entries.begin()+b);
        if(clique(t+1,list)){cerr<<"Improvement at rank "<<i<<endl;exit(1);}
    }
    cout<<"deletions "<<t<<" subsets "<<n<<" candidates with multiplicity "<<entries.size()
        <<" largest list "<<max_avail<<" clique tests "<<tested<<" improvements 0"<<endl;
}
int main(){
    for(int i=0;i<32;i++)for(int j=0;j<7;j++){
        int p; char sep; if(!(cin>>p)||p<0||p>=43)return 2;
        if(j<6&&(!(cin>>sep)||sep!=','))return 2;
        incidence[p]|=Mask{1}<<i;
        base[i]|=Set{1}<<p;
    }
    for(int i=0;i<32;i++){
        assert(popcount(base[i])==7);
        for(int j=0;j<i;j++)assert(popcount(base[i]&base[j])<2);
    }
    list_sets(0,7,0,0,0);
    for(int i=0;i<=32;i++)if(histogram[i])cout<<i<<' '<<histogram[i]<<'\n';
    cout<<"pool "<<pool.size()<<endl;
    for(int i=0;i<=32;i++){
        C[i][0]=C[i][i]=1;
        for(int j=1;j<i;j++) C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    uint64_t total=32;for(auto h:histogram)total+=h;
    assert(total==32224114);
    for(int t=0;t<=cutoff;t++)test(t);
}
