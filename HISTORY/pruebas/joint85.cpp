// P85. Prohibicion de tres, cuatro y cinco puntas en la rama impar.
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
int root(0),barrier=7;bool noMore;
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
    bool maximum(int z,Mask s,int r){
        const int t=1-z;
        const Mask q=g.all()^s;
        Mask leaves=0,p=0,c=0,h=0;
        for(int i:Indices{s}){
            int d=g.to[z][i]+g.contacts(i,s);
            if(d<3)return false;
            if(d==3)leaves|=bit(i);
        }
        if(!leaves)need(z,3,s);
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
            if(r==3)for(int i:Indices{c})for(int j:Indices{g.adj[i]&c})if(j>i)
               for(int k:Indices{g.adj[i]&g.adj[j]&c})if(k>j){
                  Mask tri=bit(i)|bit(j)|bit(k);
                  for(int x:Indices{q&~tri})if(g.to[t][x]+g.contacts(x,q&~tri)<5)return false;
               }
            for(int i:Indices{c})if(g.contacts(i,p)>1)return false;
            for(int i:Indices{h}){
                Mask a=p&g.adj[i];
                for(int j:Indices{a})for(int l:Indices{a})for(int v:Indices{a})if(j<l&&l<v&&!(h&g.adj[i]&g.adj[j]&g.adj[l]&g.adj[v]))need(t,7,q,bit(j)|bit(l)|bit(v)|bit(i));
            }
            return true;
        }
        if(r==2){
            for(int i:Indices{c}){
                Mask a=g.adj[i]&p;
                for(int j:Indices{g.adj[i]&c}){
                    Mask w=a&g.adj[j];if(j<i||!w)continue;
                    if(sizeOf(w)>5)return false;
                    for(int x:Indices{leaves}){
                        int l=g.contacts(x,bit(i)|bit(j));
                        if(l==0)return false;
                        if(l==1&&sizeOf(w&~g.adj[x])>1)return false;
                    }
                }
                for(int j:Indices{a})for(int l:Indices{a}){
                    if(j<l&&!(c&g.adj[i]&g.adj[j]&g.adj[l]))
                        need(t,6,q,bit(i)|bit(j)|bit(l));
                }

            }
            return true;
        }
        for(int i:Indices{p})for(int j:Indices{p&g.adj[i]}){
            if(j<=i)continue;
            Mask support=p&g.adj[i]&g.adj[j];
            for(int v:Indices{support}) if(g.adj[v]&support)return false;
            Mask l=p&g.adj[i];
            while(l){Mask old=l;for(int a:Indices{old})if(g.contacts(a,l)<2)l^=bit(a);
               if(l==old)return false;}
            if(!support)need(t,5,q,bit(i)|bit(j));
            for(int x:Indices{leaves})
                if(!(g.adj[x]&(bit(i)|bit(j))))return false;

        }
        return true;
    }
    bool screen(){
        Mask q=g.all();
        while(q){Mask t=q;
           for(int i:Indices{t})if(g.contacts(i,q)<4)q^=bit(i);
           if(q==t){if(sizeOf(t)<=10)return false;break;}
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
                if(n>=4&&edges[s]>3*n-6+max(0,2*(n-13)-1))return false;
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
            if(r>=1&&r<=4&&ex[z][s]==-H&&!maximum(z,s,r))return false;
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
        if(h==3&&x==3&&noMore)return false;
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
                if(r==2){
                   
                   for(int i:Indices{c})for(int j:Indices{g.adj[i]&c}){
                      Mask w=p&g.adj[i]&g.adj[j];if(j<i||!w)continue;
                      int l=sizeOf(x&(bit(i)|bit(j)));
                      if(l==0)return false;
                      if(l==1&&sizeOf(w&~x)>1)return false;
                   }
                }
                if(r==1){
                    
                    for(int i:Indices{p&~x})if(g.adj[i]&p&~x)return false;
                }
            }else{
                int deg=h+sizeOf(x&~s);
                Mask a=p&x;
                if(deg<5)return false;
                if(r>=2&&deg==5&&a)return false;
                if(r==3&&deg<=7){
                   auto l=x&c;
                   if(deg==5||sizeOf(l)>=deg-4){
                     for(int i:Indices{c})for(int j:Indices{c&g.adj[i]})if(j>i)
                      for(int k:Indices{c&g.adj[i]&g.adj[j]})if(k>j&&deg-sizeOf(x&(bit(i)|bit(j)|bit(k)))<5)return false;
                   }
                }
                if(r>=3&&deg==6&&sizeOf(a)>1)return false;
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
            auto price=[&](auto &v){int j=g.a[v.front().side];return v.size()+(j>=barrier?50000:0);};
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
    Mask group[MAX];int n=0;
    for(int i=0;i<root;i++){
       bool ok=false;
       for(int a=0;a<n;a++){
          int j=countr_zero(group[a]);
          if((i<2)==(j<2)&&g.to[0][i]==g.to[0][j]&&g.to[1][i]==g.to[1][j]&&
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
       key|=o.h<<MAX;
       if(find(used.begin(),used.end(),key)!=used.end())continue;
       used.push_back(key);
       if(!exclude(g.take(o.side,o.h,o.x)))return false;
    }
    return true;
}
int main(int argc,char** argv){
    H=1;
    State p;p.f[0]=p.f[1]=H;
    if(argc!=3)return 2;
    int a=atoi(argv[1]),b=atoi(argv[2]);
    if(!((a==3&&(b==1||b==0))||(a==2&&(b>=0&&b<=2))||(a==1&&b==1)))return 2;
    p.k=a+b+3;p.a[0]=a+1;p.a[1]=b+1;
    barrier=(b==2?6:7);root=p.k;noMore=(a!=2||b!=1);
    for(int i=0;i<2;i++){
      p.adj[i]=p.all()^bit(i);
      p.to[0][i]=3-a;
      p.to[1][i]=3-b;
    }
    for(int i=2;i<p.k;i++){
      p.adj[i]=3;p.to[0][i]=p.to[1][i]=3;
    }
    bool verified=exclude(p);
    cout<<"size nodes extended\n";
    for(int k=root;k<=MAX;k++)cout<<k<<" "<<total[k]<<" "<<kept[k]<<"\n";
    cout<<(verified?"tree exhausted":"incomplete")<<"\n";
    return !verified;
}

