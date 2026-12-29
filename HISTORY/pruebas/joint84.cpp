// P84. Triangulo de seises con ajustado, orden impar. H=1 para la envolvente comun.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

using Mask=unsigned;
constexpr int MAX=13;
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
int surplus(int h){return max(0,2*h-1)-H*int(-5<=h&&h<=6);}

struct Rule{
    int side, r;
    Mask s, low3, low5, low6, low7;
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
    int k=4;
    int a[2]={2,2},f[2]={0,1};
    Mask adj[MAX]={14,13,3,3};
    int to[2][MAX]={{2,2,3,3},{3,3,3,3}};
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
int root(0);
struct Test{
    const State &g;
    int edges[N],ex[2][N],bound[3][N];
    vector<Rule> rules;
    vector<Demand> demands;
    explicit Test(const State& g):g(g){}
    void need(int side,int h,Mask part,Mask req=0){
        demands.push_back({side,h,part,req});
    }
    void peel(int z,Mask s){
        Mask q=s;
        while(q){
            Mask old=q;
            for(int i:Indices{old})
                if(g.to[z][i]+g.contacts(i,q)<4)q^=bit(i);
            if(q==old)break;
        }
        if(q)need(z,-3,q);
    }
    bool screen(){
        Mask q=g.all();
        while(q){
           Mask old=q;
           for(int i:Indices{old})if(g.contacts(i,q)<4)q^=bit(i);
           if(q==old){if(sizeOf(q)<=10)return false;break;}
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
                if(n>=4&&edges[s]>3*n-6)return false;
                for(int z=0;z<2;z++){
                    ex[z][s]=ex[z][q]+added+g.to[z][i]-3;
                    if(ex[z][s]>surplus(n-g.a[z]))return false;
                }
            }
            bound[2][s]=n<2?10:3*n-3-edges[s]+max(0,2*(n+1-13)-1);
            for(int z=0;z<2;z++)
                bound[z][s]=3+surplus(n+1-g.a[z])-ex[z][s];
        }
        for(int z=0;z<2;z++)for(Mask s=0;s<=g.all();s++){
            int r=g.a[z]-sizeOf(s);
            if(r>=1&&r<=2&&ex[z][s]==-H){
               int t=1-z; Mask q=g.all()^s,p=0,leaves=0;
               for(int i:Indices{s})if(g.to[z][i]+g.contacts(i,s)==3)leaves|=bit(i);
               for(int i:Indices{q})if(g.to[t][i]+g.contacts(i,q)==5)p|=bit(i);
               rules.push_back({z,r,s,leaves,p});
            }
            if((r>=0&&ex[z][s]==-H)||(r>=-1&&ex[1-z][g.all()^s]>-H))peel(z,s);
        }
        for(auto& row:bound)
            for(int i=0;i<g.k;i++)
                for(Mask s=0;s<=g.all();s++)
                    if(!(s&bit(i)))row[s]=min(row[s],row[s|bit(i)]);
        return true;
    }

    bool candidate(int z,int h,Mask x)const{
        int cross=8-h-sizeOf(x);
        for(Mask w=x;;w=(w-1)&x){
            if(sizeOf(w)>bound[2][w]||sizeOf(w)+cross>bound[1-z][w])return false;
            if(!w)break;
        }
        for(const auto& info:rules){
            int r=info.r;
            Mask p=info.low5,c=info.low6,s=info.s;
            if(z==info.side){
                int deg=h+sizeOf(x&s);
                if(deg<3)return false;
                if(deg>3)continue;
                if(r==1){
                    
                    for(int i:Indices{p&~x})if(g.adj[i]&p&~x)return false;
                }
            }else{
                int deg=h+sizeOf(x&~s);
                Mask a=p&x;
                if(deg<5)return false;
                if(r>=2&&deg==5&&a)return false;

                if(r==1&&deg==5){
                    for(int i:Indices{a}){
                        if(info.low3&~x&~g.adj[i])return false;
                    }
                }
            }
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
            for(auto o:pool[demand.side])if(demand.accepts(o.h,o.x))list.push_back(o);
            if(list.empty())return false;
            auto price=[&](auto &v){int j=g.a[v.front().side];return v.size()+(j>=9?50000:0);};
            if(options.empty()||price(list)<price(options))options.swap(list);
        }
        assert(!options.empty());
        return true;
    }
};
uint64_t total[MAX+1],kept[MAX+1];
bool exclude(const State& g){
    
    total[g.k]++;
    if(g.a[0]>9||g.a[1]>9){cerr<<"larger wing deficit\n";return false;}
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
    for(auto o:options)if(!exclude(g.take(o.side,o.h,o.x)))return false;
    return true;
}
int main(int argc,char** argv){
    H=1;
    State p;p.f[0]=p.f[1]=H;
    auto root=[&](string lab, vector<string> links, vector<int> d,int A,int B){
        p.k=lab.size();p.a[0]=A;p.a[1]=B;
        assert(p.k==A+B+1);
        for(int i=0;i<p.k;i++)p.adj[i]=0;
        for(auto pair:links){
           int i=lab.find(pair[0]),j=lab.find(pair[1]);
           p.adj[i]|=bit(j);p.adj[j]|=bit(i);
        }
        for(int i=0;i<p.k;i++){
           p.to[0][i]=d[i];p.to[1][i]=8-d[i]-sizeOf(p.adj[i]);
        }
    };
    root("abctpz",{"ab","bc","ca","at","bt","ct","ap","pt","pz","tz"},{2,2,2,0,2,3},4,1);
    bool verified=exclude(p);
    cout<<"size nodes extended\n";
    for(int k=6;k<=MAX;k++)cout<<k<<" "<<total[k]<<" "<<kept[k]<<"\n";
    cout<<(verified?"tree exhausted":"incomplete")<<"\n";
    return !verified;
}

