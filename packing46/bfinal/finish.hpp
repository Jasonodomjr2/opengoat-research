#ifndef PACKING46_FINISH_HPP
#define PACKING46_FINISH_HPP

// Case B singleton completion for 46_7. No global mutable state.
// Points 0..41 are in groups x/6, tags are 42..44, pivot 45.
// type[x] is i for an anchor of the line L_i missing tag i, 3 for ordinary.
// support[x] is a 21-bit mask of the plain rows containing point x.

#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

namespace bfinal {
using Mask=std::uint64_t;
using Rows=std::uint32_t;
using Types=std::array<int,42>;
using Supports=std::array<Rows,42>;
constexpr Mask bit(int i) {return Mask(1)<<i;}
constexpr Mask group(int j) {return Mask(63)<<(6*j);}
constexpr Mask all=bit(42)-1;
constexpr Mask tags=Mask(7)<<42;
inline int card(Mask x) {return __builtin_popcountll(x);}
inline int take(Mask& s) { int i=__builtin_ctzll(s); s &= s-1; return i; }
inline void require(bool ok,const char *msg) { if (!ok) throw std::runtime_error(msg); }

// One ordinary symbol in each retained group must have a row support
// disjoint from the anchor and all other chosen ordinary symbols.
inline bool select_disjoint(const Rows *s,const Mask *sets,int n,int skip,Rows occupied) {
    if (n<=skip) return true;
    Mask m=sets[0];
    while (m) {
        Rows r=s[take(m)];
        if (!(r&occupied) && select_disjoint(s,sets+1,n-1,skip,r|occupied)) return true;
    }
    return skip && select_disjoint(s,sets+1,n-1,0,occupied);
}

// Partial filter. Supply all anchors with their point groups and row
// supports. A bit set in known means that group's ordinary symbols have
// been filled as well. The other ordinary supports are ignored.
// Assumes a valid partial array. It is a necessary test only.
inline bool anchor_filter(const int *type,const Rows *s,unsigned known=127) {
    Mask anchors=0;
    for (int x=0;x<42;x++) if (type[x]!=3) anchors|=bit(x);
    for (Mask z=anchors;z;) {
        int h=take(z);
        if (card(s[h])==5) continue;
        if (card(s[h])!=4) return false;
        int n=0,skip=1;
        Mask sets[6];
        for (int j=0;j<7;j++) if (j!=h/6) {
            if (known&(1u<<j)) {
                Mask choices=0;
                for (Mask w=group(j)&~anchors;w;) {
                    int x=take(w);
                    if (!(s[x]&s[h])) choices|=bit(x);
                }
                if (!choices) { if (--skip<0) return false; }
                else sets[n++]=choices;
            } else {
                int blocked=0;
                for (Mask w=group(j)&anchors;w;) {
                    int x=take(w);
                    blocked+=!(s[x]&s[h]);
                }
                // Four distinct points of this group already meet h on
                // plain lines. At most two remain eligible.
                if (blocked>=2 && --skip<0) return false;
            }
        }
        if (!select_disjoint(s,sets,n,skip,0)) return false;
    }
    return true;
}

struct Problem {
    Types type{};
    Supports supports{};
    Mask anchors[3]{}, active[3]{}, ordinary=0;
    Mask plain[21]{};
    int demand[42]{};

    // Validate all 31 prescribed lines and point degree ranges.
    void load(const int *t,const Rows *s) {
        std::copy(t,t+42,type.begin());
        std::copy(s,s+42,supports.begin());
        ordinary=0;
        std::fill_n(anchors,3,0); std::fill_n(active,3,0);
        std::fill_n(plain,21,0);
        for (int x=0;x<42;x++) {
            int i=t[x];
            require(i>=0 && i<=3,"bad symbol type");
            require(s[x]<bit(21),"row support outside 21 rows");
            int d=card(s[x]);
            if (i==3) {
                ordinary|=bit(x);
                require(d>=3 && d<=6,"ordinary degree outside 3..6");
                demand[x]=6-d;
            } else {
                require(!(group(x/6)&anchors[i]),"repeated group in a double-tag line");
                anchors[i]|=bit(x);
                require(d==4 || d==5,"anchor degree outside 4..5");
                if (d==4) active[i]|=bit(x);
                demand[x]=5-d;
            }
            for (Mask w=s[x];w;) {
                int r=take(w);
                require(!(group(x/6)&plain[r]),"two symbols of a group in a row");
                plain[r]|=bit(x);
            }
        }
        for (int i=0;i<3;i++) {
            require(card(anchors[i])==5,"double-tag line has wrong size");
            require(card(active[i])>=4,"too many degree-five anchors in a line");
        }
        for (int r=0;r<21;r++) {
            require(card(plain[r])==7,"bad plain row size");
            for (int i=0;i<3;i++)
                require(card(anchors[i]&plain[r])<=1,"plain row meets a double-tag line twice");
            for (int q=0;q<r;q++)
                require(card(plain[r]&plain[q])<=1,"two plain rows repeat a pair");
        }
    }

    void load(const std::string& t,const std::string& rows) {
        require(t.size()==42 && rows.size()==147,"expected a type word of length 42 and a row word of length 147");
        Types a{}; Supports s{};
        for (int x=0;x<42;x++) a[x]=t[x]-'0';
        for (int r=0;r<21;r++) for (int j=0;j<7;j++) {
            int y=rows[r*7+j]-'0';
            require(y>=0 && y<6,"symbol index outside 0..5");
            s[j*6+y] |= Rows(1)<<r;
        }
        load(a.data(),s.data());
    }

    bool local() const { return anchor_filter(type.data(),supports.data()); }
    struct Slot {
        int tag;
        int anchor;
        std::vector<Mask> options;
    };
    std::array<Slot,15> slots;
    Mask adjacent[42]{};
    Mask chosen[15]{};
    Mask per_tag[3]{};
    Mask partners[42]{};
    std::uint64_t nodes=0;
    void cliques(int k,Mask pool,Mask current,std::vector<Mask>& out) const {
        if (!k) { out.push_back(current); return; }
        while (card(pool)>=k) {
            int v=take(pool);
            cliques(k-1,pool&adjacent[v],current|bit(v),out);
        }
    }
    bool prepare() {
        Mask usable=ordinary;
        for (Mask w=ordinary;w;) {
            int x=take(w);
            if (!demand[x]) usable^=bit(x);
        }
        for (int x=0;x<42;x++) {
            adjacent[x]=0;
            for (Mask w=usable&~group(x/6);w;) {
                int y=take(w);
                if (!(supports[x]&supports[y])) adjacent[x]|=bit(y);
            }
        }
        int n=0;
        for (int i=0;i<3;i++) {
            Mask h=active[i];
            for (int j=0;j<5;j++) {
                Slot& q=slots[n++];
                q.tag=i;
                q.anchor=h?take(h):-1;
                q.options.clear();
                if (q.anchor>=0) cliques(5,adjacent[q.anchor],bit(q.anchor),q.options);
                else cliques(6,usable,0,q.options);
                if (q.options.empty()) return false;
            }
        }
        std::sort(slots.begin(),slots.end(),[](const Slot& a,const Slot& b) {
            return a.options.size()<b.options.size();
        });
        std::fill_n(per_tag,3,0);
        std::fill_n(partners,42,0);
        return true;
    }
    bool fits(int i,Mask m) const {
        if (m&per_tag[i]) return false;
        for (Mask w=m;w;) {
            int x=take(w);
            if (!demand[x] || (m&partners[x])) return false;
        }
        return true;
    }
    bool search(int depth=0) {
        nodes++;
        if (depth==15) {
            return std::all_of(demand,demand+42,[](int d){return d==0;});
        }
        const Slot& q=slots[depth];
        for (Mask m:q.options) if (fits(q.tag,m)) {
            chosen[depth]=m;
            per_tag[q.tag]|=m;
            for (Mask w=m;w;) {
                int x=take(w);
                demand[x]--;
                partners[x]|=m^bit(x);
            }
            bool ok=search(depth+1);
            for (Mask w=m;w;) {
                int x=take(w);
                demand[x]++;
                partners[x]^=m^bit(x);
            }
            per_tag[q.tag]^=m;
            if (ok) return true;
        }
        return false;
    }
    std::vector<Mask> checked_witness() const {
        std::vector<Mask> lines;
        for (int j=0;j<7;j++) lines.push_back(bit(45)|group(j));
        for (int i=0;i<3;i++) lines.push_back((tags^bit(42+i))|anchors[i]);
        for (Mask m:plain) lines.push_back(m);
        for (int i=0;i<15;i++) lines.push_back(bit(42+slots[i].tag)|chosen[i]);
        int count[46]{};
        for (int i=0;i<46;i++) {
            require(card(lines[i])==7 && lines[i]<bit(46),"invalid witness line");
            for (int j=0;j<i;j++) require(card(lines[i]&lines[j])<=1,"invalid witness pair");
            for (Mask w=lines[i];w;) ++count[take(w)];
        }
        for (int d:count) require(d==7,"invalid witness degree");
        return lines;
    }
    bool complete(bool filtering=true) {
        if ((filtering && !local()) || !prepare() || !search()) return false;
        checked_witness();
        return true;
    }
};
} // namespace bfinal
#endif
