// Diagnostic and certificate-generator front end. No result from this file is trusted.
// C++20. All masks are unsigned, n <= 17, state values within ordinary graph bounds.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace p10 {
using Mask = std::uint32_t;
inline constexpr int MAX = 17;
inline int pc(Mask u){return std::popcount(u);}
inline Mask bit(int i){assert(0<=i&&i<=MAX);return Mask(1)<<i;}
struct Indices{
    Mask b;
    struct It{
        Mask u;
        int operator*()const{return std::countr_zero(u);}
        It& operator++(){u&=u-1;return *this;}
        bool operator!=(It v)const{return u!=v.u;}
    };
    It begin()const{return {b};}
    It end()const{return {0};}
};
struct Limits {
    int floor,extra;
    bool tight=false; // short extension at distances 3, 4 and 5, only for extra=2
    int barrier=8;    // preference only, never prunes a row
};
struct Row {
    int z,d; Mask x;
    int u()const{return 8-d-pc(x);}
    bool operator==(const Row&)const=default;
};
struct State {
    int n=0,eps=0,a[2]={},f[2]={};
    Mask adj[MAX]={};
    int c[2][MAX]={};
    Mask all()const{return bit(n)-1;}
    int contacts(int i,Mask b)const{return pc(adj[i]&b);}
    State take(Row r)const{
        if(n>=MAX||r.z<0||r.z>1||r.x>all()||r.d<0||r.d>3||r.u()<0)
            throw std::invalid_argument("out-of-range row");
        State h=*this;
        h.n++; h.a[r.z]++; h.f[r.z]+=r.d-3;
        h.adj[n]=r.x;
        h.c[r.z][n]=r.d;
        h.c[1-r.z][n]=r.u();
        for(int i:Indices{r.x}){
            h.adj[i]|=bit(n);
            if(--h.c[r.z][i]<0)throw std::invalid_argument("insufficient contact capacity");
        }
        return h;
    }
};
inline State makeRoot(int e,int shape=0) {
    if((e!=0&&e!=1)||(shape!=0&&shape!=1))throw std::invalid_argument("unknown root");
    State g;
    g.n=3;g.eps=e;
    g.a[0]=1-shape;g.a[1]=2-e+shape;
    g.f[0]=e;g.f[1]=1+2*shape;
    for(int i=0;i<3;i++){g.c[0][i]=g.c[1][i]=3;g.adj[i]=7u^bit(i);}
    return g;
}
enum class Fail { none,cap,small,dense };
struct Reject {Fail kind=Fail::none; int z=0; Mask s=0;};
enum class Kind { rest,one,both,unite };
struct Need {
    Kind kind;
    int z; Mask s,w;
    bool enabled(int b)const{return kind==Kind::unite||kind==Kind::both||b==z;}
    Mask part(int b,Mask all)const{return kind==Kind::unite?(all^w):kind==Kind::both?(b?all^s:s):w;}
    bool accepts(Row r,Mask all)const{
        if(kind==Kind::unite)return pc(r.x&w)>=5;return enabled(r.z)&&r.d+pc(r.x&part(r.z,all))<=3;
    }
};
inline int fix(int b){return b<=0?6:b==1?3:b==2?1:0;}
inline int surplus(int k,int e,int extra,int t,bool tight=false){
    int j=std::max(-t,t-e), add=j<=2?-e:extra;
    if(tight&&extra==2&&j>=3)add=j==3?1-e:j==4?1:j==5?2-e:2;
    return std::max(0,2*t-e)+add+std::max(fix(k+t),fix(k+e-t));
}
inline int small(int k,int e,int l){return std::max(0,2*(l-k)-e)+fix(2*k+e-l);}
inline int floorAt(const State& g,const Limits& p){
    int k=p.floor;
    for(int z=0;z<2;z++){
        int contacts=0;
        k=std::max(k,g.a[z]+std::max(0,(8-g.eps+g.f[z])/3));
        for(int i:Indices{g.all()}){
            contacts+=g.c[z][i];
            k=std::max(k,g.a[z]+g.c[z][i]);
        }
        k=std::max(k,g.a[z]+(contacts-11-2*g.f[z]-2*p.extra)/2);
    }
    return k;
}
struct Test {
    int k=0;
    Reject reject;
    std::vector<int> edges,ex[2],A,L[2],sup,sub[2];
    std::vector<Mask> argA,argL[2],stop[2];
    std::vector<unsigned char> queued[2];
    std::vector<Need> needs;
    std::vector<Row> pool[2],rows;
    Need chosen{};
    Mask positive[2]={};

    // A false result comes with a concrete reject. Arrays are complete only on true.
    bool screen(const State& g,const Limits& p){
        if(g.n<0||g.n>MAX||g.eps<0||g.eps>1||p.floor<8||p.extra< -1||p.extra>2)
            throw std::invalid_argument("state or limits out of range");
        reject={}; needs.clear();rows.clear();pool[0].clear();pool[1].clear();
        k=floorAt(g,p);
        int e=g.eps;
        auto cap=[&](int t){return surplus(k,e,p.extra,t,p.tight);};
        Mask all=g.all(),q=all;
        while(q){
            Mask t=q;
            for(int i:Indices{t})if(g.contacts(i,q)<4)q^=bit(i);
            if(q==t){
                int twice=0;
                for(int i:Indices{t})twice+=g.contacts(i,t);
                int l=pc(t);
                if(2*k+e>=l+3&&twice>10*l-2*(2*k+e)-12){
                    reject={Fail::dense,0,t};return false;
                }
                break;
            }
        }
        if(q&&p.extra==0&&p.floor<=9){
          std::vector<Mask> stack{q},seen;
          while(!stack.empty()&&seen.size()<100){
             Mask u=stack.back();stack.pop_back();
             if(std::find(seen.begin(),seen.end(),u)!=seen.end())continue;
             seen.push_back(u);
             int v=0;
             for(int i:Indices{u})v+=g.contacts(i,u);
             if(pc(u)+3<=2*k+e&&v>10*pc(u)-2*(2*k+e)-12){reject={Fail::dense,0,u};return false;}
             Mask b=all^u;
             while(b){
                Mask a=b;
                for(int i:Indices{a})if(g.c[0][i]+g.c[1][i]+g.contacts(i,b)<=3)b^=bit(i);
                if(a==b)break;
             }
             if(b||2*k+e>g.n)needs.push_back({Kind::unite,2,u,all^b});
             for(int i:Indices{u}){
                Mask c=u^bit(i);
                while(c){
                  Mask a=c;
                  for(int j:Indices{a})if(g.contacts(j,c)<=3)c^=bit(j);
                  if(a==c)break;
                }
                if(c&&std::find(seen.begin(),seen.end(),c)==seen.end())stack.push_back(c);
             }
          }
        }
        edges.resize(all+1);A.resize(all+1);
        for(int z=0;z<2;z++){
            positive[z]=0;
            for(int i:Indices{all})if(g.c[z][i]>0)positive[z]|=bit(i);
            ex[z].resize(all+1);L[z].resize(all+1);stop[z].resize(all+1);
            queued[z].assign(all+1,0);
            if(g.a[z]<k||g.f[z]>=-4)needs.push_back({Kind::rest,z,0,0});
            ex[z][0]=-g.f[z];
        }
        edges[0]=0;
        for(Mask s=0;s<=all;s++){
            int l=pc(s);
            if(s){
                int i=std::countr_zero(s);
                Mask t=s&(s-1);
                int r=g.contacts(i,t);
                edges[s]=edges[t]+r;
                if(l>=3&&edges[s]>3*l-6+small(k,e,l)){
                    reject={Fail::small,0,s};return false;
                }
#ifdef P10_DENSE_ALL
                // The maximal marked core may contain a much smaller obstruction.
                if(l>=5&&!(s&~q)&&edges[s]>=2*l&&l+3<=2*k+e&&5*l<edges[s]+2*k+e+6){
                    bool core=true;
                    for(int j:Indices{s})if(g.contacts(j,s)<4){core=false;break;}
                    if(core){reject={Fail::dense,0,s};return false;}
                }
#endif
                for(int z=0;z<2;z++)ex[z][s]=ex[z][t]+r+g.c[z][i]-3;
            }
            A[s]=l<2?10:3*l-3-edges[s]+small(k,e,l+1);
            for(int z=0;z<2;z++){
                if(ex[z][s]>cap(l-g.a[z])){
                    reject={Fail::cap,z,s};return false;
                }
                stop[z][s]=s;
                for(int i:Indices{s})if(g.c[z][i]+g.contacts(i,s)<=3){
                    stop[z][s]=stop[z][s^bit(i)];break;
                }
            }
        }
        for(Mask s=0;s<=all;s++){
            Mask t=all^s;
            for(int z=0;z<2;z++){
                int i=pc(s)-g.a[z],j=pc(t)-g.a[1-z];
                int x=ex[z][s],y=ex[1-z][t];
                L[z][s]=std::max(3+x-cap(i-1),5+y-cap(j+1));
                Mask w=stop[z][s];
                if(w&&!queued[z][w]&&((i<e&&x>=-e)||(i<=e&&y> -e)||y>p.extra+fix(k+e-i))){
                    needs.push_back({Kind::one,z,s,w});queued[z][w]=1;
                }
            }
            if(s&&t&&stop[0][s]==s&&stop[1][t]==t)
                needs.push_back({Kind::both,0,s,0});
        }
        return true;
    }
    // Subset and superset transforms do not overwrite raw A, L or ex.
    void transforms(const State& g){
        Mask all=g.all();
        sup=A;argA.resize(all+1);
        for(Mask s=0;s<=all;s++)argA[s]=s;
        for(int z=0;z<2;z++){sub[z]=L[z];argL[z]=argA;}
        for(Mask b=1;b<=all;b*=2)for(Mask t=0;t<=all;t+=2*b)
            for(Mask s=t;s<t+b;s++){
                if(sup[s]>sup[s+b]){sup[s]=sup[s+b];argA[s]=argA[s+b];}
                for(int z=0;z<2;z++)if(sub[z][s+b]<sub[z][s]){
                    sub[z][s+b]=sub[z][s];argL[z][s+b]=argL[z][s];
                }
            }
    }
    bool candidate(const State& g,Row r)const{
        if(r.d<0||r.d>3||r.u()<0||(r.x&~positive[r.z]))return false;
        Mask outside=g.all()^r.x;
        for(Mask w=r.x;;w=(w-1)&r.x){
            if(pc(w)>sup[w]||pc(w)+r.d<sub[r.z][w|outside])return false;
            if(!w)break;
        }
        return true;
    }
    void gather(const State& g){
        transforms(g);
        for(int z=0;z<2;z++){
            pool[z].clear();
            for(Mask x=positive[z];;x=(x-1)&positive[z]){
                for(int d=std::max(0,sub[z][g.all()^x]);d<=std::min(3,8-pc(x));d++){
                    Row r{z,d,x};
                    if(candidate(g,r))pool[z].push_back(r);
                }
                if(!x)break;
            }
        }
    }
    // A true result selects a justified demand. Its rows can be empty (a leaf).
    // A false result means no demand, hence no refutation.
    bool choose(const State& g,const Limits& p){
        gather(g);rows.clear();
        bool found=false;int price=0;
        std::vector<Row> tmp;
        for(Need need:needs){
            tmp.clear();int side=0;
            for(int z=0;z<2;z++)if(need.enabled(z))
                for(Row r:pool[z])if(need.accepts(r,g.all())){
                    tmp.push_back(r);side=std::max(side,g.a[z]);
                }
            int next=int(tmp.size())+(side>=p.barrier?5000000:0);
            if(!found||next<price){chosen=need;rows.swap(tmp);found=true;price=next;}
            if(rows.empty())break;
        }
        return found;
    }
};
} // namespace p10
