// Pair-compatibility search for extensions of any 21- to 23-row array.
struct Lift {
    struct Cand { U pts; int edges, excess; };
    vector<Cand> initial;
    U line[23]={}, allowed[42], choice[6];
    unsigned contain[42]={};
    int d[42], n, omit, budget, target, limit, hmin;
    bool full;
    static U bit(int i){return U(1)<<i;}
    static U col(int j){return U(63)<<(6*j);}
    int edges=0;
    long long attempts=0,nodes=0,candidates=0;
    // Build row and point data. Each point is a pair (column,symbol).
    void init(int count, int needed, int h, bool maximal) {
        n=count;target=needed;hmin=h;full=maximal;
        U all=bit(42)-1;
        for(int i=0;i<42;i++)allowed[i]=all&~col(i/6);
        for(int j=0;j<n;j++){
            for(int k=0;k<j;k++){
                U intersection=line[j]&line[k];assert(popcount(intersection)<=1);
                edges+=!intersection;
            }
            for(U v=line[j];v;v&=v-1){
                int i=countr_zero(v);
                allowed[i]&=~line[j];
                contain[i]|=unsigned(1)<<j;
            }
        }
        // With 33 blocks and all degrees <=6 the total disjoint-pair count
        // is 18 - sum choose(6-d,2). Bound 22 below permits control at 32.
        assert(n+target==26||n+target==27);
        budget=(n+target==27?18:22)-edges;
        limit=36-hmin-n-target;
    }
    // Select the non-omitted columns. Distinct symbols in the same column
    // are incompatible automatically.
    void gen(U points, unsigned shared, int left, U pool, int excess) {
        if(!left){
            int cost=n-popcount(shared)+excess;
            if(cost<=budget)initial.push_back({points,cost,excess});
            return;
        }
        while(popcount(pool)>=left){
            int i=countr_zero(pool);pool&=pool-1;
            gen(points|bit(i),shared|contain[i],left-1,pool&allowed[i],excess);
        }
    }
    // Try a compatible clique in the block list, enforcing point capacities,
    // the cost in disjoint pairs and the excess number of unused points taken.
    bool solve(int left,int b,int extra,const vector<Cand>&pool,U saturated) {
        nodes++;
        if(!left)return true;
        vector<Cand> next;
        for(int i=0;i+left<=int(pool.size());i++){
            auto a=pool[i];
            if(a.edges>b||a.excess>extra||a.pts&saturated)continue;
            U forbid=saturated;
            for(U v=a.pts;v;v&=v-1){int j=countr_zero(v);if(++d[j]==6)forbid|=bit(j);}
            next.clear();
            for(int k=i+1;k<int(pool.size());k++){
                auto c=pool[k];
                if(c.pts&forbid)continue;
                U same=c.pts&a.pts;
                if(popcount(same)>1)continue;
                c.edges+=!same;
                if(c.edges+a.edges<=b&&c.excess+a.excess<=extra)next.push_back(c);
            }
            if(int(next.size())>=left-1 && solve(left-1,b-a.edges,extra-a.excess,next,forbid)){
                choice[left-1]=a.pts;return true;
            }
            for(U v=a.pts;v;v&=v-1)--d[countr_zero(v)];
        }
        return false;
    }
    bool run(){
        U fullcols=0;
        for(int i=0;i<42;i++)if(popcount(contain[i])==6)fullcols|=bit(i/6);
        if(popcount(fullcols)>1)return false;
        for(omit=0;omit<7;omit++){
            if(fullcols&&!(fullcols&bit(omit)))continue;
            attempts++;
            U pool=0;
            for(int i=0;i<42;i++){
                d[i]=popcount(contain[i])+(i/6!=omit);
                if(i/6!=omit&&d[i]<6)pool|=bit(i);
            }
            initial.clear();
            int pairmax=full?limit-(target-1)+1:limit+1;
            for(int mask=1;mask<64;mask++){
                int count=popcount(unsigned(mask));
                if((full&&count==1)||count>pairmax)continue;
                U points=U(mask)<<(6*omit);
                unsigned shared=0;U ok=pool;
                for(U v=points;v&&ok;v&=v-1){
                    int i=countr_zero(v);if(d[i]==6){ok=0;break;}
                    ok&=allowed[i];shared|=contain[i];
                }
                if(ok)gen(points,shared,7-count,ok,count-1);
            }
            candidates+=initial.size();
            if(int(initial.size())>=target&&solve(target,budget,limit,initial,0))return true;
        }
        return false;
    }
};
