// P70. Cualquier nodo superviviente es un fallo del certificado.
// g++ -std=c++20 -O3 pruebas/joint70.cpp -o datos/joint70
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

using Mask=unsigned;
constexpr int MAX=11;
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
int surplus(int h){return max(0,2*h-1);}

struct Rule{
    int side, r;
    Mask s, low3, low5, low6;
};
struct Demand{
    int side;
    Mask part, required, triangle;
    bool accepts(Mask x)const{
        if(triangle!=0)return sizeOf(x&part)==2 && (x&part&~triangle)==0;
        return (x&part)==required;
    }
};
struct State{
    int k=3;
    int a[2]={1,1};
    Mask adj[MAX]={6,5,3};
    int to[2][MAX]={{3,3,3},{3,3,3}};
    Mask all()const{return bit(k)-1;}
    int contacts(int i,Mask s)const{return sizeOf(adj[i]&s);}
    State take(int side,Mask x)const{
        State next=*this;
        next.k++;
        next.a[side]++;
        next.adj[k]=x;
        next.to[side][k]=3;
        next.to[1-side][k]=5-sizeOf(x);
        for(int i:Indices{x}){
            next.adj[i]|=bit(k);
            next.to[side][i]--;
        }
        return next;
    }
};
struct Test{
    const State &g;
    int edges[N],ex[2][N],bound[3][N];
    vector<Rule> rules;
    vector<Demand> demands;
    explicit Test(const State& g):g(g){}
    void need(int side,Mask part,Mask req=0,Mask tri=0){
        demands.push_back({side,part,req,tri});
    }
    void peel(int z,Mask s){
        Mask q=s;
        while(q){
            Mask old=q;
            for(int i:Indices{old})
                if(g.to[z][i]+g.contacts(i,q)<4)q^=bit(i);
            if(q==old)break;
        }
        if(q)need(z,q);
    }
    bool maximum(int z,Mask s,int r){
        const int t=1-z;
        const Mask q=g.all()^s;
        Mask leaves=0,p=0,c=0,h=0;
        for(int i:Indices{s}){
            int d=g.to[z][i]+g.contacts(i,s);
            if(d<3)return false;
            if(d==3)leaves|=bit(i);
        }
        if(!leaves)need(z,s);
        for(int i:Indices{q}){
            int d=g.to[t][i]+g.contacts(i,q);
            if(d<5)return false;
            if(d==5)p|=bit(i);
            if(d==6)c|=bit(i);
            if(d==7)h|=bit(i);
        }
        rules.push_back({z,r,s,leaves,p,c});
        if(r>=2){
            for(int i:Indices{p})if(g.adj[i]&p)return false;
        }
        if(r>=3){
            for(int i:Indices{c})if(g.contacts(i,p)>1)return false;
            for(int i:Indices{h})if(g.contacts(i,p)>2)return false;
            return true;
        }
        if(r==2){
            for(int i:Indices{c}){
                Mask a=g.adj[i]&p;
                for(int v:Indices{leaves})
                    if(sizeOf(a&~g.adj[v])>1)return false;
                for(int j:Indices{a})for(int l:Indices{a}){
                    if(j<l&&!(c&g.adj[i]&g.adj[j]&g.adj[l]))
                        need(t,q,bit(i)|bit(j)|bit(l));
                }
                for(int j:Indices{c&g.adj[i]}){
                    if(i<j&&sizeOf(a&g.adj[j])==1)need(t,q,bit(i)|bit(j));
                }
            }
            return true;
        }
        for(int i:Indices{p})for(int j:Indices{p&g.adj[i]}){
            if(j<=i)continue;
            Mask support=p&g.adj[i]&g.adj[j];
            if(sizeOf(support)>2)return false;
            if(!support)need(t,q,bit(i)|bit(j));
            for(int x:Indices{leaves})
                if(!(g.adj[x]&(bit(i)|bit(j))))return false;
            for(int u:Indices{support}){
                if(u<=j)continue;
                Mask K=bit(i)|bit(j)|bit(u);
                Mask missed=0;
                for(int x:Indices{leaves}){
                    Mask absent=K&~g.adj[x];
                    if(sizeOf(absent)!=1||(absent&missed))return false;
                    missed|=absent;
                }
                Mask ears=(support|(g.adj[u]&(g.adj[i]|g.adj[j])))&p&~K;
                if(!ears)need(t,q,0,K);
            }
        }
        return true;
    }
    bool screen(){
        for(int z=0;z<2;z++){
            need(z,0);
            for(int i=0;i<g.k;i++){
                assert(g.to[z][i]>=0);
                assert(g.to[0][i]+g.to[1][i]+sizeOf(g.adj[i])==8);
            }
        }
        edges[0]=ex[0][0]=ex[1][0]=0;
        for(Mask s=0;s<=g.all();s++){
            int n=sizeOf(s);
            if(s){
                int i=countr_zero(s);
                Mask q=s&(s-1);
                int added=g.contacts(i,q);
                edges[s]=edges[q]+added;
                if(n>=4&&edges[s]>3*n-7)return false;
                for(int z=0;z<2;z++){
                    ex[z][s]=ex[z][q]+added+g.to[z][i]-3;
                    if(ex[z][s]>surplus(n-g.a[z]))return false;
                }
            }
            bound[2][s]=n<3?10:3*n-4-edges[s];
            for(int z=0;z<2;z++)
                bound[z][s]=3+surplus(n+1-g.a[z])-ex[z][s];
        }
        for(int z=0;z<2;z++)for(Mask s=0;s<=g.all();s++){
            int r=g.a[z]-sizeOf(s);
            if(r>=1&&!ex[z][s]&&!maximum(z,s,r))return false;
            if((r>=0&&!ex[z][s])||ex[1-z][g.all()^s]>0)peel(z,s);
        }
        for(auto& row:bound)
            for(int i=0;i<g.k;i++)
                for(Mask s=0;s<=g.all();s++)
                    if(!(s&bit(i)))row[s]=min(row[s],row[s|bit(i)]);
        return true;
    }
    bool candidate(int z,Mask x)const{
        int cross=5-sizeOf(x);
        for(Mask w=x;;w=(w-1)&x){
            if(sizeOf(w)>bound[2][w]||sizeOf(w)+cross>bound[1-z][w])return false;
            if(!w)break;
        }
        for(const auto& info:rules){
            int r=info.r;
            Mask p=info.low5,c=info.low6,s=info.s;
            if(z==info.side){
                if(s&x)continue;
                if(r==1){
                    for(int i:Indices{p&~x})if(g.adj[i]&p&~x)return false;
                    for(int i:Indices{p&x})for(int j:Indices{p&x&g.adj[i]}){
                        if(j<=i||!(g.adj[i]&g.adj[j]&p&~x))continue;
                        for(int v:Indices{info.low3})
                            if((g.adj[v]&bit(i))&&(g.adj[v]&bit(j)))return false;
                    }
                }
                if(r==2)for(int i:Indices{c})
                    if(g.contacts(i,p&~x)>1)return false;
            }else{
                int deg=3+sizeOf(x&~s);
                Mask a=p&x;
                if(deg<5)return false;
                if(r>=2&&deg==5&&a)return false;
                if(r>=3&&deg==6&&sizeOf(a)>1)return false;
                if(r>=3&&deg==7&&sizeOf(a)>2)return false;
                if(r==1&&deg==5){
                    for(int i:Indices{a}){
                        if(info.low3&~x&~g.adj[i])return false;
                        for(int j:Indices{a&g.adj[i]})
                            if(sizeOf(g.adj[i]&g.adj[j]&p)>=2)return false;
                    }
                }
                if(r==2&&deg==6)for(int v:Indices{info.low3})
                    if(sizeOf(a&~g.adj[v])>1)return false;
            }
        }
        return true;
    }
    bool choose(int &side,vector<Mask> &options){
        vector<Mask> pool[2];
        for(int z=0;z<2;z++){
            Mask free=0;
            for(int i=0;i<g.k;i++)if(g.to[z][i])free|=bit(i);
            for(Mask x=free;x;x=(x-1)&free)
                if(2<=sizeOf(x)&&sizeOf(x)<=5&&candidate(z,x))pool[z].push_back(x);
        }
        for(const auto& demand:demands){
            vector<Mask> list;
            for(Mask x:pool[demand.side])if(demand.accepts(x))list.push_back(x);
            if(list.empty())return false;
            if(options.empty()||list.size()<options.size()){
                options.swap(list);
                side=demand.side;
            }
        }
        assert(!options.empty());
        return true;
    }
};
uint64_t total[MAX+1], kept[MAX+1];
bool exclude(const State& g){
    total[g.k]++;
    if(g.a[0]>8||g.a[1]>8)return false;
    Test t(g);
    if(!t.screen())return true;
    int side=-1;
    vector<Mask> options;
    if(!t.choose(side,options))return true;
    kept[g.k]++;
    if(g.k==MAX){
        cerr<<"Surviving partial assignment\n";
        for(int i=0;i<g.k;i++)cerr<<g.adj[i]<<' '<<g.to[0][i]<<' '<<g.to[1][i]<<'\n';
        return false;
    }
    for(Mask x:options)if(!exclude(g.take(side,x)))return false;
    return true;
}
int main(){
    bool verified=exclude(State{});
    cout<<"size nodes extended\n";
    for(int k=3;k<=MAX;k++)cout<<k<<" "<<total[k]<<" "<<kept[k]<<"\n";
    cout<<(verified?"tree exhausted":"incomplete")<<"\n";
    return !verified;
}
