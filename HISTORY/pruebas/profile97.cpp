// H97. Dependencias de la raiz de triangulo.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

using Mask=unsigned;
constexpr int MAX=15;
constexpr int N=1<<MAX;
int sizeOf(Mask a){return popcount(a);}
Mask bit(int i){return Mask(1)<<i;}
struct Indices{
    Mask a;
    struct Iter{
        Mask b;
        int operator*()const{return countr_zero(b);}
        Iter& operator++(){b&=b-1;return *this;}
        bool operator!=(const Iter& y)const{return b!=y.b;}
    };
    Iter begin()const{return {a};}
    Iter end()const{return {0};}
};
int H;
int parity, depth;
int surplus(int h){return max(0,2*h-parity)-H*int(-depth<=h&&h<=depth+parity);}
int small(int size){return max(0,2*(size-14+parity)-parity);}

struct Rule{
    int side, r;
    Mask s, low3, low5, low6;
};
struct Option{int side,h;Mask x;};
struct Demand{
    int side,h;
    Mask part, required;
    bool accepts(int degree, Mask x)const{
        int q=degree+sizeOf(x&part);
        return (h<0?q<=-h:q==h) && !(required&~x);
    }
};
struct State{
    int k=0;
    int a[2]={},f[2]={0,1};
    Mask adj[MAX]={};
    int to[2][MAX]={};
    Mask all()const{return bit(k)-1;}
    int contacts(int i,Mask s)const{return sizeOf(adj[i]&s);}
    State take(int side,int h,Mask x)const{
        State next=*this;
        next.k++;
        next.a[side]++;
        next.adj[k]=x;
        next.to[side][k]=h;next.f[side]+=h-3;
        next.to[1-side][k]=8-h-sizeOf(x);
        for(int i:Indices{x}){
            next.adj[i]|=bit(k);
            next.to[side][i]--;
        }
        return next;
    }
};
int root(0),barrier=8;
struct Test{
    const State &g;
    int edges[N],ex[2][N],bound[3][N],lower[2][N];
    Mask stop[2][N];
    vector<Rule> rules;
    vector<Demand> demands;
    explicit Test(const State& g):g(g){}
    void need(int side,int h,Mask part,Mask req=0){
        demands.push_back({side,h,part,req});
    }
    // Un testigo de una demanda con side=2 puede pertenecer a cualquiera
    // de los dos restos. Se conservan ambas posibilidades en choose().
    bool screen(){
        Mask q=g.all();
        while(q){Mask t=q;
           for(int i:Indices{t})if(g.contacts(i,q)<4)q^=bit(i);
           if(q==t){if(sizeOf(t)<=11-parity)return false;break;}
        }
        for(int z=0;z<2;z++){
            need(z,-3,0);
            for(int i=0;i<g.k;i++){
                assert(g.to[z][i]>=0);
                if(g.to[z][i]>3+g.f[z]+surplus(1-g.a[z]))return false;
                assert(g.to[0][i]+g.to[1][i]+sizeOf(g.adj[i])==8);
            }
        }
        edges[0]=0;ex[0][0]=-g.f[0];ex[1][0]=-g.f[1];
        for(Mask s=0;s<=g.all();s++){
            int n=sizeOf(s);if(!s&&(-g.f[0]>surplus(-g.a[0])||-g.f[1]>surplus(-g.a[1])))return false;
            if(s){
                int i=countr_zero(s);
                Mask q=s&(s-1);
                int added=g.contacts(i,q);
                edges[s]=edges[q]+added;
                if(n>=4&&edges[s]>3*n-6+small(n))return false;
                for(int z=0;z<2;z++){
                    ex[z][s]=ex[z][q]+added+g.to[z][i]-3;
                    if(ex[z][s]>surplus(n-g.a[z]))return false;
                }
            }
            bound[2][s]=n<2?10:3*n-3-edges[s]+small(n+1);
            for(int z=0;z<2;z++)
                {
                 bound[z][s]=3+surplus(n+1-g.a[z])-ex[z][s];
                 lower[z][s]=3+ex[z][s]-surplus(n-1-g.a[z]);
               }
        }
        for(int z=0;z<2;z++)for(Mask s=0;s<=g.all();s++){
            int r=g.a[z]-sizeOf(s);

            stop[z][s]=s;
            for(int i:Indices{s})if(g.to[z][i]+g.contacts(i,s)<=3){stop[z][s]=stop[z][s^bit(i)];break;}
            if((r>=1-parity&&ex[z][s]>=-H)||(r>=-parity&&ex[1-z][g.all()^s]>-H)||ex[1-z][g.all()^s]>0){
                 if(stop[z][s])need(z,-3,stop[z][s]);
            }
        }
        for(Mask s=0;s<=g.all();s++){
            Mask t=g.all()^s;
            if(stop[0][s]!=s||stop[1][t]!=t||!s||!t)continue;
            if(ex[0][s]>0||ex[1][t]>0)continue;
            need(2,-3,s,t);
        }
        for(Mask b=1;b<=g.all();b*=2){
            for(Mask t=0;t<=g.all();t+=2*b){
                for(auto& row:lower)
                    for(Mask s=t;s<t+b;s++)row[s+b]=max(row[s],row[s+b]);
                for(auto& row:bound)
                    for(Mask s=t;s<t+b;s++)row[s]=min(row[s],row[s+b]);
            }
        }
        return true;
    }

    bool candidate(int z,int h,Mask x)const{

        int cross=8-h-sizeOf(x);

        for(Mask w=x;;w=(w-1)&x){
            if(sizeOf(w)>bound[2][w]||sizeOf(w)+cross>bound[1-z][w]||sizeOf(w)+h<lower[z][w|(g.all()^x)])return false;
            if(!w)break;
        }
        return true;
    }
    bool choose(vector<Option> &options){
        vector<Option> pool[2];
        for(int z=0;z<2;z++){
            Mask free=0;
            for(int i=0;i<g.k;i++)if(g.to[z][i])free|=bit(i);
            for(Mask x=free;x;x=(x-1)&free)
                for(int h=3-g.f[z];h<=3;h++){
                   int u=8-h-sizeOf(x);
                   if(0<=u&&u<=3+g.f[1-z]&&candidate(z,h,x))pool[z].push_back({z,h,x});
                }
        }
        for(const auto& demand:demands){
            vector<Option> list;
            if(demand.side==2){
                for(int z=0;z<2;z++){
                    Mask w=z?demand.required:demand.part;
                    for(auto o:pool[z])if(o.h+sizeOf(o.x&w)<=3)list.push_back(o);
                }
            }else{
                for(auto o:pool[demand.side])if(demand.accepts(o.h,o.x))list.push_back(o);
            }
            if(list.empty())return false;
            auto price=[&](auto &v){int j=0;for(auto u:v)j=max(j,g.a[u.side]);return v.size()+(j>=barrier?50000:0);};
            if(options.empty()||price(list)<price(options))options.swap(list);
        }
        assert(!options.empty());
        return true;
    }
};
uint64_t total[MAX+1],kept[MAX+1];
bool exclude(const State& g){

    static uint64_t count=0;if(++count>3000000){cerr<<"node limit\n";return false;}
    total[g.k]++;if(count%100000==0)cerr<<"progress "<<count<<" "<<g.k<<endl;
    if(g.a[0]>10-parity||g.a[1]>10-parity){cerr<<"larger wing deficit\n";return false;}
    Test t(g);
    if(!t.screen())return true;
    vector<Option> options;
    if(!t.choose(options))return true;
    kept[g.k]++;
    if(g.k==MAX){
        cerr<<"Surviving partial assignment "<<g.a[0]<<' '<<g.a[1]<<" df "<<g.f[0]<<' '<<g.f[1]<<'\n';
        for(int i=0;i<g.k;i++)cerr<<g.adj[i]<<' '<<g.to[0][i]<<' '<<g.to[1][i]<<'\n';
        return false;
    }
    // Las filas gemelas pueden permutarse dentro de cualquier clase.
    // La clave distingue grado y resto de procedencia.
    Mask group[MAX];int n=0;
    for(int i=0;i<g.k;i++){
       bool ok=false;
       for(int a=0;a<n;a++){
          int j=countr_zero(group[a]);
          if(g.to[0][i]==g.to[0][j]&&g.to[1][i]==g.to[1][j]&&
            !((g.adj[i]^g.adj[j])&~(bit(i)|bit(j)))){group[a]|=bit(i);ok=true;break;}
       }
       if(!ok)group[n++]=bit(i);
    }
    vector<Mask> used;
    for(auto o:options){
       Mask key=o.x;
       for(int a=0;a<n;a++){
          Mask t=group[a];int q=sizeOf(o.x&t);key&=~t;
          for(int b=0;b<q;b++){key|=t&-t;t&=t-1;}
       }
       key|=(o.h+4*o.side)<<MAX;
       if(find(used.begin(),used.end(),key)!=used.end())continue;
       used.push_back(key);
       if(!exclude(g.take(o.side,o.h,o.x)))return false;
    }
    return true;
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    parity=atoi(argv[1]);depth=atoi(argv[2]);H=parity;
    State p;
    p.k=root=3;p.a[0]=1;p.a[1]=2-parity;
    p.f[0]=H;p.f[1]=1;
    for(int i=0;i<3;i++){
      p.adj[i]=7^bit(i);
      p.to[0][i]=p.to[1][i]=3;
    }
    bool verified=exclude(p);
    cout<<"size nodes extended\n";
    for(int k=root;k<=MAX;k++)cout<<k<<" "<<total[k]<<" "<<kept[k]<<"\n";
    cout<<(verified?"tree exhausted":"incomplete")<<"\n";
    return !verified;
}
