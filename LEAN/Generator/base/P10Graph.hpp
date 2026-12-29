// Projection witnesses for P10Search. Only explicit matches count.
// Keys allow collisions and are never treated as certificates.
#pragma once
#include "P10Search.hpp"
#include <unordered_map>
#include <unordered_set>

namespace p10 {
struct Projection {
    bool flip=false;
    std::array<int,MAX> perm{};
    std::array<std::vector<int>,2> removed; // insertion order, reverse to serialize
};
inline bool verifyProjection(const State& g,const State& t,const Projection& w){
    if(g.eps!=t.eps||g.n<t.n||t.n<0||g.n>MAX)return false;
    Mask active=g.all(); State h=g;
    for(int z=0;z<2;z++){
        for(int i:w.removed[z]){
            if(i<0||i>=g.n||!(active&bit(i))||h.c[z][i]>3)return false;
            active^=bit(i);
            h.a[z]--;h.f[z]+=3-h.c[z][i];
            for(int j:Indices{active&g.adj[i]})h.c[z][j]++;
        }
        int b=z^int(w.flip);
        if(h.a[z]!=t.a[b]||h.f[z]!=t.f[b])return false;
    }
    for(int i=0;i<t.n;i++){
        int j=w.perm[i];
        if(j<0||j>=g.n||!(active&bit(j)))return false;
        active^=bit(j);
        for(int z=0;z<2;z++)if(h.c[z^int(w.flip)][j]!=t.c[z][i])return false;
    }
    if(active)return false;
    for(int i=0;i<t.n;i++)for(int j=0;j<t.n;j++)
        if(bool(g.adj[w.perm[i]]&bit(w.perm[j]))!=bool(t.adj[i]&bit(j)))return false;
    return true;
}
class Book {
    using U=std::uint64_t;
    struct Record {State t; U id;};
    std::unordered_multimap<U,Record> cache;
    static inline U mix(U u){
        u^=u>>30;u*=0xbf58476d1ce4e5b9ULL;
        u^=u>>27;u*=0x94d049bb133111ebULL;
        return u^(u>>31);
    }
    static U key(const State& g,Mask active,int s){
        U h[MAX]={};
        for(int i:Indices{active})h[i]=mix(1+g.c[s][i]+19*g.c[1-s][i]);
        U ans=mix(pc(active)+32*g.a[s]+1024*g.a[1-s]+32768*(g.f[s]+8)+1048576*(g.f[1-s]+8));
        for(int i:Indices{active}){
            U h2=h[i];
            for(int j:Indices{g.adj[i]&active})h2+=7*h[j];
            ans+=mix(h2);
        }
        return ans;
    }
    static bool iso(const State& h,const State& t,Mask tests[MAX],Projection& w,int i,Mask used){
        if(i==t.n)return true;
        for(int j:Indices{tests[i]&~used}){
            bool ok=true;
            for(int l=0;l<i;l++)if(bool(h.adj[j]&bit(w.perm[l]))!=bool(t.adj[i]&bit(l))){ok=false;break;}
            if(!ok)continue;
            w.perm[i]=j;
            if(iso(h,t,tests,w,i+1,used|bit(j)))return true;
        }
        return false;
    }
    bool read(const State& g,const State& h,Mask active,Projection& w,U& id){
        if(pc(active)>remember)return false;
        reads++;
        for(int s=0;s<2;s++){
            auto [p,q]=cache.equal_range(key(h,active,s));
            for(;p!=q;p++){
                auto &t=p->second.t;
                if(t.n!=pc(active)||t.a[0]!=h.a[s]||t.a[1]!=h.a[1-s]||t.f[0]!=h.f[s]||t.f[1]!=h.f[1-s])continue;
                Mask tests[MAX]={};
                for(int i=0;i<t.n;i++)for(int j:Indices{active})
                    if(t.c[0][i]==h.c[s][j]&&t.c[1][i]==h.c[1-s][j])tests[i]|=bit(j);
                if(iso(h,t,tests,w,0,0)){
                    w.flip=s;
                    if(!verifyProjection(g,t,w))throw std::logic_error("failed projection replay");
                    found[g.n-pc(active)]++;swaps+=s;id=p->second.id;
                    return true;
                }
            }
        }
        return false;
    }
    bool project(const State& g,const State& h,Mask active,U vis,Projection& w,U& id,std::unordered_set<U>& seen){
        walks++;
        if(read(g,h,active,w,id))return true;
        if(g.n-pc(active)>=depth||pc(active)<=4)return false;
        for(int z=0;z<2;z++){
            if(h.a[z]<=amin)continue;
            for(int i:Indices{active}){
                int d=h.c[z][i];
                if(d>3||h.f[z]+3-d>fmax)continue;
                auto next=vis|(U(1)<<(i+z*MAX));
                if(depth>1&&!seen.insert(next).second)continue;
                State u=h;
                u.a[z]--;u.f[z]+=3-d;
                for(int j:Indices{active&h.adj[i]})u.c[z][j]++;
                w.removed[z].push_back(i);
                if(project(g,u,active^bit(i),next,w,id,seen))return true;
                w.removed[z].pop_back();
            }
        }
        return false;
    }
public:
    int depth=1,remember=13,amin=1,fmax=1;
    U limit=2000000,found[MAX+1]={},walks=0,reads=0,swaps=0;
    U size()const{return cache.size();}
    void add(const State& g,U id){
        if(depth>=0&&g.n<=remember&&size()<limit)cache.emplace(key(g,g.all(),0),Record{g,id});
    }
    bool lookup(const State& g,U& id,Projection& w){
        if(depth<0||g.n>remember+depth||cache.empty())return false;
        w.removed[0].clear();w.removed[1].clear();
        std::unordered_set<U> seen;
        return project(g,g,g.all(),0,w,id,seen);
    }
};
} // namespace p10

