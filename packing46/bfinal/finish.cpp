#include "finish.hpp"
#include <iostream>
#include <sstream>
using namespace bfinal;
int main(int argc,char** argv) {
    std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
    bool fast=true;
    if (argc==2 && std::string(argv[1])=="--full") fast=false;
    else if (argc!=1) {std::cerr<<"usage: finish [--full] < arrays.txt\n"; return 2;}
    std::size_t lineNo=0,n=0,local=0,noSlot=0,noSearch=0,passed=0;
    Problem p;
    std::string line;
    try {
        while (std::getline(std::cin,line)) {
            ++lineNo;
            std::istringstream in(line);
            std::string t,r,extra;
            if (!(in>>t)) continue;
            require((in>>r) && !(in>>extra),"expected exactly two words");
            p.load(t,r); ++n;
            if (fast && !p.local()) { ++local; continue; }
            if (!p.prepare()) { ++noSlot; continue; }
            if (!p.search()) { ++noSearch; continue; }
            auto blocks=p.checked_witness(); ++passed;
            std::cout<<"witness for instance "<<n<<"\n";
            for (Mask w:blocks) {
                while (w) std::cout<<take(w)<<' ';
                std::cout<<'\n';
            }
        }
        require(std::cin.eof() && !std::cin.bad(),"input failure");
        require(n,"empty input");
    } catch(const std::exception& e) {
        std::cerr<<"line "<<lineNo<<": "<<e.what()<<"\n"; return 2;
    }
    std::cout<<"instances "<<n<<"\nfailed_anchor_filter "<<local
             <<"\nempty_slot "<<noSlot<<"\nfailed_exact_cover "<<noSearch
             <<"\nsearch_nodes "<<p.nodes<<"\nextendible "<<passed<<"\n";
    return passed?1:0;
}
