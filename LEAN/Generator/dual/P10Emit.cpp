// Untrusted generator for the BL.Mask proof stream. C++20.
// P10Emit FILE PROFILE NODE_BUDGET [BARRIER DEPTH REMEMBER [z d q]...]
// FILE "-" sends the exact stream to stdout. Diagnostics go to stderr.
// Profiles 0,1 K0; 2,3 K0 with extra=2; 4,5 K1; 6 K1 odd with D=0.
#include "P10Graph.hpp"
#include "BLRowGen.hpp"
#include <charconv>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <string_view>
using namespace p10;
using U=std::uint64_t;
using Word=std::uint32_t;
struct Generator{
    Limits p{};
    U maxNodes=0,nodes=0,rejected=0,expanded=0,leaves=0,reused=0,memo=0,bytes=0;
    U seen[MAX+1]={};
    Book book;
    Test t;
    std::vector<Row> path;
    std::vector<Word> words,offset,refs;
    std::vector<int> sizes;
    std::vector<unsigned char> used;
    Word pos()const{
        if(words.size()>=std::numeric_limits<Word>::max())
            throw std::length_error("stream exceeds word offset bound");
        return Word(words.size());
    }
    void put(Word v){words.push_back(v);}
    bool stop(const State& g,const char* why){
        std::cerr<<"incomplete "<<why<<" "<<g.n<<" a "<<g.a[0]<<" "<<g.a[1]<<" f "<<g.f[0]<<" "<<g.f[1]<<"\n";
        for(auto r:path)std::cerr<<r.z<<" "<<r.d<<" "<<r.x<<"\n";
        return false;
    }
    void link(U id,const Projection& w){
        if(id>=offset.size())throw std::logic_error("forward projection reference");
        put(18);refs.push_back(pos());put(Word(id));used[id]=1;
        put(w.flip);put(Word(w.removed[0].size()));put(Word(w.removed[1].size()));
        for(const auto& removed:w.removed)
            for(auto i=removed.rbegin();i!=removed.rend();i++)put(*i);
        for(int i=0;i<sizes[id];i++)put(w.perm[i]);
    }
    void branch(){
        auto [kind,z,s,w]=t.chosen;
        switch(kind){
            case Kind::rest:put(2*(4+z));return;
            case Kind::one:put(2*(6+z));put(s);put(w);return;
            case Kind::both:put(16);put(s);return;
        }
        throw std::logic_error("bad branch");
    }
    void reject(){
        auto [kind,z,s]=t.reject;
        switch(kind){
            case Fail::cap:put(2*z);break;
            case Fail::price:put(2*(10+z));break;
            case Fail::small:put(4);break;
            case Fail::dense:put(6);break;
            default:throw std::logic_error("missing rejection reason");
        }
        put(s);
    }
    bool visit(const State& g){
        if(nodes>=maxNodes)return stop(g,"budget");
        nodes++;seen[g.n]++;
        Projection w;
        U id;
        if(book.lookup(g,id,w)){
            link(id,w);reused++;return true;
        }
        if(!t.screen(g,p)){reject();rejected++;return true;}
        if(!t.choose(g,p))return stop(g,"no-need");
        if(g.n>=MAX&&!t.rows.empty())return stop(g,"depth");
        Word start=pos();
        branch();
        Cover cov=coverRows(g,t);
        words.insert(words.end(),cov.code.begin(),cov.code.end());
        if(cov.children.empty())leaves++;
        else{
            expanded++;
            for(Row r:cov.children){
                path.push_back(r);if(!visit(g.take(r)))return false;path.pop_back();
            }
        }
        if(g.n<=book.remember&&book.size()<book.limit&&book.depth>=0){
            book.add(g,offset.size());
            offset.push_back(start);used.push_back(0);sizes.push_back(g.n);
        }
        return true;
    }
    void compact(){
        for(std::size_t i=0;i<offset.size();i++)if(used[i]){
            words.at(offset[i])|=1;
            offset[i]=Word(memo++);
        }
        for(Word i:refs)words[i]=offset.at(words[i]);
    }
    void write(std::ostream& out){
        for(Word w:words)do{
            out.put(char(48+(w&31u)+(w>=32?32:0)));
            bytes++;w>>=5;
        }while(w);
        out.flush();
        if(!out)throw std::runtime_error("cannot write certificate");
    }
};
static int number(std::string_view s){
    int u;
    auto r=std::from_chars(s.data(),s.data()+s.size(),u);
    if(r.ec!=std::errc{}||r.ptr!=s.data()+s.size())throw std::invalid_argument("invalid integer");
    return u;
}
int main(int argc,char** argv)try{
    if(argc<4||(argc>7&&(argc-7)%3)){
        std::cerr<<"P10Emit FILE PROFILE NODE_BUDGET [BARRIER DEPTH REMEMBER [z d q]...]\n";return 2;
    }
    std::string file=argv[1];
    if(file!="-"&&std::filesystem::exists(file))throw std::invalid_argument("output already exists");
    int mode=number(argv[2]),budget=number(argv[3]);
    if(mode<0||mode>=7||budget<1)throw std::invalid_argument("profile or budget out of range");
    int eps=mode==6?1:mode%2;
    int shape=mode>=4;
    Generator r;
    r.p.raised=shape;
    r.p.floor=mode<2?9-eps:mode<4?18-eps:mode<6?39-eps:18;
    r.p.extra=mode<2?0:mode<4?2:mode<6?0:-1;
    r.p.tight=mode==2||mode==3;
    r.book.amin=1-shape;r.book.fmax=1+2*shape;
    r.maxNodes=budget;
    if(argc>4)r.p.barrier=number(argv[4]);
    if(argc>5)r.book.depth=number(argv[5]);
    if(argc>6)r.book.remember=number(argv[6]);
    if(r.book.depth>MAX||r.book.remember>MAX||r.book.depth< -1||r.book.remember<0)
        throw std::invalid_argument("book limits out of range");
    State g=makeRoot(eps,shape);
    for(int i=7;i+2<argc;i+=3)g=g.take({number(argv[i]),number(argv[i+1]),Mask(number(argv[i+2]))});
    auto start=std::chrono::steady_clock::now();
    bool success=r.visit(g);
    if(success){
        r.compact();
        if(file=="-")r.write(std::cout);
        else{std::ofstream out(file,std::ios::binary);r.write(out);out.close();if(!out)return 2;}
    }
    std::cerr<<"profile "<<mode<<" "<<(success?"emitted":"incomplete")<<" nodes "<<r.nodes
        <<" rejected "<<r.rejected<<" expanded "<<r.expanded<<" leaves "<<r.leaves
        <<" reused "<<r.reused<<" memo "<<r.memo<<" words "<<r.words.size()<<" bytes "<<r.bytes
        <<" sec "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
    std::cerr<<"swaps "<<r.book.swaps<<" hits";
    for(int i=0;i<=r.book.depth;i++)std::cerr<<" "<<r.book.found[i];
    std::cerr<<"\n";
    for(int i=3;i<=MAX;i++)if(r.seen[i])std::cerr<<i<<" "<<r.seen[i]<<"\n";
    return !success;
}catch(const std::exception& e){std::cerr<<"error "<<e.what()<<"\n";return 2;}
