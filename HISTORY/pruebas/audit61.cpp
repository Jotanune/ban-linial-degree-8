// Auditoria de las prolongaciones de P53. No lee listas de raices.
// g++ -std=c++20 -O3 -march=native pruebas/audit61.cpp -o pruebas/audit61.bin
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
using namespace std;
constexpr int N=13;
using U=uint32_t;
constexpr U bit(int i){return 1u<<i;}
constexpr U first(int i){return bit(i)-1;}
struct Graph {
    int w[N]{};
    U adj[N]{};
    void add(int v,U earlier,int weight) {
        w[v]=weight;
        adj[v]=earlier;
        while(earlier){
            int i=countr_zero(earlier); earlier&=earlier-1;
            adj[i]|=bit(v);
        }
    }
};

struct Records {
    uint64_t schemes=0,roots=0;
    uint64_t entered[N+1]{},valid[N+1]{};
};
struct Data {int e=0,excess=0;};
struct Audit {
    int r,q,horizon,base,L;
    int cap[N+1]{};
    Records counts;
    int degree[N]{};
    Data table[bit(N)];
    Audit(int minSize,int peak,int depth):r(minSize),q(peak),horizon(depth){
        L=max(7,2*r-6);
        base=q ? r : r+1;
        cap[r]=q;
        for(int j=r+1;j<=horizon;++j)
            cap[j]=min(2*(j-6)+(j>10),(j*cap[j-1]+3*j-L)/(j-1));
    }
    // Enumerar los tipos (peso,grado) bajo orden lexicografico creciente.
    // d_i=w_i+2+u_i, u_i>=0. Se fijan de antemano ambas sumas.
    void types(int i,int W,int surplus,Graph &g){
        if(W<base-i || W>3*(base-i) || surplus<0)return;
        if(i==base){
            if(surplus==0){++counts.schemes; edges(0,g);}
            return;
        }
        for(int w=1;w<=3;w++)for(int u=0;u<=surplus;u++){
            int d=w+2+u;
            if(d>=base || d>w+5)continue;
            if(i && pair(w,d)<pair(g.w[i-1],degree[i-1]))continue;
            g.w[i]=w; degree[i]=d;
            types(i+1,W-w,surplus-u,g);
        }
    }
    // Definir las aristas a la derecha de i. Dos futuros vertices
    // indistinguibles pueden permutarse, dejando el uno primero.
    void edges(int i,const Graph &g){
        if(i==base){
            ++counts.roots;
            branch(base,g);
            return;
        }
        int need=degree[i]-popcount(g.adj[i]);
        U open=0,forced=0,twins=0;
        for(int v=i+1;v<base;v++){
            int left=degree[v]-popcount(g.adj[v]);
            if(left<0 || left>base-1-i)return;
            if(left>0)open|=bit(v);
            if(left==base-1-i)forced|=bit(v);
            if(v>i+1 && g.w[v]==g.w[v-1] && degree[v]==degree[v-1]
                && g.adj[v]==g.adj[v-1])twins|=bit(v);
        }
        need-=popcount(forced); open^=forced;
        if(need<0 || popcount(open)<need)return;
        U pick=open;
        do {
            if(popcount(pick)==need){
                U a=pick|forced;
                if(!(a&twins&~(a<<1))){
                    auto child=g;
                    child.adj[i]|=a;
                    for(int j=i+1;j<base;j++)if(a&bit(j))child.adj[j]|=bit(i);
                    edges(i+1,child);
                }
            }
            if(!pick)break;
            pick=(pick-1)&open;
        }while(true);
    }
    // Cada bajo externo en T que triangula una arista sin testigo en
    // Q se reserva para esa unica arista.
    bool seven(const Graph &g,int n,U Q)const{
        U lows=0;
        for(int i=0;i<n;++i)if(Q&bit(i)){
            int d=popcount(g.adj[i]&Q);
            if(d<g.w[i]+2)return false;
            if(d==g.w[i]+2)lows|=bit(i);
        }
        int need[N]{};
        for(int x=0;x<n;x++)if(lows&bit(x))
        for(int y=0;y<x;y++)if((lows&g.adj[x])&bit(y)){
            bool missing=!(lows&g.adj[x]&g.adj[y]);
            if(missing){++need[x];++need[y];}
            for(int z=0;z<n;z++)if(!(Q&bit(z)) && popcount(g.adj[z]&Q)==g.w[z]+2){
                int hit=popcount(g.adj[z]&(bit(x)|bit(y)));
                if(!hit)return false;
                if(hit==1 && missing)++need[z];
            }
        }
        for(int i=0;i<n;i++)if(need[i]>3-g.w[i])return false;
        return true;
    }
    // Actualizar los valores en los subconjuntos nuevos. Las entradas
    // heredadas tienen mascaras mas pequenas y no se sobrescriben.
    bool numeric(const Graph &g,int n){
        int begin=n==base ? 1 : int(bit(n-1));
        for(int a=begin;a<int(bit(n));a++){
            U s=a;
            int v=bit_width(s)-1, k=popcount(s);
            U rest=s^bit(v);
            int inc=popcount(g.adj[v]&rest);
            int e=table[rest].e+inc, b=table[rest].excess+inc-g.w[v];
            table[s]={e,b};
            if(k>=3 && e>3*k-6)return false;
            if(b>=0 && (k<r || b>cap[k] || e>3*k-L))return false;
        }
        return true;
    }
    bool peel(const Graph &g,int n)const{
        U rest=first(n);
        while(rest){
            int i=0;
            for(;i<n;++i)if((rest&bit(i)) && popcount(g.adj[i]&rest)<=3)break;
            if(i==n)return popcount(rest)>10;
            rest^=bit(i);
        }
        return true;
    }
    bool uncovered(const Graph &g,U a,U outside)const{
        while(outside){
            int v=countr_zero(outside);outside&=outside-1;
            if(popcount(g.adj[v]&a)>=g.w[v]+2)return false;
        }
        return true;
    }
    void branch(int n,const Graph &g){
        ++counts.entered[n];
        if(!peel(g,n) || !numeric(g,n))return;
        U all=first(n),free=0;
        assert(table[all].excess>=0);
        for(int i=0;i<n;i++){
            int d=popcount(g.adj[i]);
            assert(d<=g.w[i]+5);
            if(d<g.w[i]+5)free|=bit(i);
        }
        U request=all;
        auto key=[&](U a){return pair(popcount(a),popcount(a&free));};
        for(U a=1;a<=all;++a)if(table[a].excess>=0){
            if(r==6 && popcount(a)==7 && table[a].excess==2 && !seven(g,n,a))return;
            if(key(a)<key(request) && uncovered(g,a,all^a))request=a;
        }
        ++counts.valid[n];
        if(n==horizon){
            cout<<"SURVIVOR "<<r<<" "<<q<<" at "<<n<<endl;
            for(int i=0;i<n;i++)cout<<i<<" "<<g.w[i]<<" "<<g.adj[i]<<endl;
            exit(1);
        }
        int edgeBudget=3*(n+1)-L-table[all].e;
        int growth=cap[n+1]-table[all].excess;
        U in=free&request, out=free^in;
        for(U a=in;a;a=(a-1)&in){
            int inside=popcount(a);
            if(inside<3 || inside>edgeBudget)continue;
            U b=out;
            while(true){
                int d=inside+popcount(b);
                int low=max({1,d-5,d-growth}), high=min(3,inside-2);
                if(d<=edgeBudget)for(int w=low;w<=high;w++){
                    Graph child=g;
                    child.add(n,a|b,w);
                    branch(n+1,child);
                }
                if(!b)break;
                b=(b-1)&out;
            }
        }
    }
    void run(){
        cout<<"Case r="<<r<<" q="<<q<<" L="<<L<<" caps";
        for(int j=r;j<=horizon;j++)cout<<" "<<cap[j];
        cout<<endl;
        int peak=cap[base];
        Graph g;
        for(int e=2*base-peak;e<=3*base-L;e++)
            types(0,e-peak,e+peak-2*base,g);
        cout<<"Schemes "<<counts.schemes<<" roots "<<counts.roots<<endl;
        for(int j=base;j<=horizon;j++)
            cout<<j<<" visited "<<counts.entered[j]<<" passed "<<counts.valid[j]<<endl;
        assert(counts.roots && counts.valid[horizon]==0);
    }
};
int main(){
    Audit(6,0,11).run();
    Audit(7,1,12).run();
    Audit(8,0,11).run();
    Audit(7,0,13).run();
    cout<<"No survivor"<<endl;
}
