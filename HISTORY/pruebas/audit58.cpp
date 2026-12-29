// Segunda enumeracion para A37. Los vertices de Y no reciben nombre
// hasta acabar de contar sus vecindades como un multiconjunto.
// g++ -std=c++20 -O3 -march=native pruebas/audit58.cpp -o pruebas/audit58.bin
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
constexpr U bit(int i) {return 1u<<i;}
constexpr U low(int n) {return bit(n)-1;}
struct Stats {
    uint64_t forests=0, started=0, prefixes=0, labelled=0, ready=0, graphs=0, rejected=0;
    void show() const {
        cout<<forests<<' '<<started<<' '<<prefixes<<' '<<labelled<<' '<<ready
            <<' '<<graphs<<' '<<rejected<<endl;
    }
};
struct Bag {
    struct Group {U contacts; int copies;};
    int size=0;
    Group g[10];
    void push(U u,int n) {if(n) g[size++]={u,n};}
};
struct Search {
    int f=0, b=0;
    U forest[15]{}, last[15]{};
    int demand[15]{}, compare[15];
    vector<U> parts;
    struct Range {int lo=11, hi=-1;};
    vector<Range> ranges[16];
    vector<U> boundary;
    vector<char> separated;
    vector<pair<U,int>> small;
    Stats &st;
    U nbr[25]{}, options[10]{};
    string label;

    Search(Stats &s):st(s) {fill_n(compare,15,-1);}
    void edge(int x,int y) {forest[x]|=bit(y);forest[y]|=bit(x);}
    void component(char kind,int size,int times){
        while(times-- > 0) {
            if(!label.empty() && label.back()==kind) compare[f]=f-size;
            label+=kind;
            parts.push_back(low(size)<<f);
            if(kind=='S'){
                for(int i=1;i<=3;i++) edge(f,f+i);
                compare[f+2]=f+1;
                compare[f+3]=f+2;
            } else if(size>1) {
                for(int i=1;i<size;i++) edge(f+i-1,f+i);
                compare[f+size-1]=f;
            }
            f+=size;
        }
    }

    // Completar una sola vecindad M de Y. Entre sus nueve parejas
    // al menos 7-r aportan a lo sumo dos incidencias comunes.
    bool feasible(U M) const {
        int r=popcount(M);
        if(r>7 || 7-r>b)return false;
        int shortest=9;
        for(U part:parts) {
            U a=M&part;
            if(popcount(a)>2) return false;
            if(popcount(a)<2) continue;
            int i=countr_zero(a), j=31-countl_zero(a);
            int path=1;
            for(U reach=bit(i); !(reach&bit(j)); ++path) reach|=boundary[reach];
            if(shortest+path<7)return false;
            shortest=min(shortest,path);
        }
        int total=0;
        for(int i=0;i<f;++i)if(M&bit(i)){
            total+=demand[i]-1;
        }
        return total<=20+r;
    }

    void run(){
        ++st.forests;
        b=35-2*f-int(parts.size());
        int pairs=0;
        for(int i=0;i<f;++i) {
            demand[i]=6-popcount(forest[i]);
            pairs+=demand[i]*(demand[i]-1)/2;
        }
        if(b<0 || pairs>135-b)return;
        ++st.started;
        boundary.assign(bit(f),0);
        separated.assign(bit(f),1);
        for(int p=0;p<=f;++p) ranges[p].resize(bit(p));
        for(U a=0;a<bit(f);++a){
            int edges=0;
            for(int i=0;i<f;++i) {
                if(popcount(forest[i]&a)>1)separated[a]=0;
                if(a&bit(i)){
                    boundary[a]|=forest[i];
                    edges+=popcount(forest[i]&a&low(i));
                }
            }
            if(popcount(a)<=3) small.push_back({a,3+popcount(a)-edges});
        }
        for(U a=0;a<bit(f);++a)if(feasible(a)){
            int n=popcount(a);
            for(int p=0;p<=f;++p){
                auto &r=ranges[p][a&low(p)];
                r.lo=min(r.lo,n); r.hi=max(r.hi,n);
            }
        }
        Bag start;
        start.push(0,10);
        visit(0,start);
    }

    // Las condiciones sobre ternas e intersecciones son hereditarias
    // al restringir las filas ya procesadas.
    bool pairTest(const Bag &bag) const {
        for(int i=0;i<bag.size;i++) {
            auto [u,nu]=bag.g[i];
            for(int j=0;j<=i;j++) {
                if(j==i && nu<2)continue;
                U v=bag.g[j].contacts, a=u&v;
                if(popcount(a)<3)continue;
                if(popcount(a)>3 || !separated[a] || (boundary[a]&(u|v)))return false;
                int n=0;
                for(int k=0;k<bag.size;++k) if((bag.g[k].contacts&a)==a)n+=bag.g[k].copies;
                if(n>2)return false;
            }
        }
        return true;
    }
    void visit(int p,const Bag &bag){
        ++st.prefixes;
        int lower=0,upper=0;
        for(int i=0;i<bag.size;i++) {
            auto [u,n]=bag.g[i];
            auto r=ranges[p][u];
            if(r.hi<0)return;
            lower+=r.lo*n; upper+=r.hi*n;
        }
        if(lower>70-2*b || upper<70-2*b || !pairTest(bag))return;
        if(p==f){enumerateY(bag); return;}
        Bag next;
        split(p,bag,next,0,demand[p],10,0);
    }
    void split(int p,const Bag &bag,Bag &out,int i,int left,int avail,U code){
        if(i==bag.size){
            assert(!left && !avail);
            if(compare[p]>=0 && last[compare[p]]<code)return;
            last[p]=code;
            visit(p+1,out);
            return;
        }
        auto [u,n]=bag.g[i];
        int minTake=max(0,left-(avail-n)), maxTake=min(n,left);
        if(ranges[p+1][u].hi<0) minTake=n;
        if(ranges[p+1][u|bit(p)].hi<0) maxTake=0;
        int base=out.size;
        for(int k=minTake;k<=maxTake;++k){
            out.push(u|bit(p),k); out.push(u,n-k);
            split(p,bag,out,i+1,left-k,avail-n,code|(low(k)<<(avail-k)));
            out.size=base;
        }
    }
    // Una eventual arista yz debe satisfacer psi<0 con todo subconjunto
    // de hasta tres vertices de F. Comprobacion directa de todos ellos.
    bool possible(U u,U v) const {
        for(auto [s,limit]:small)if(popcount(u&s)+popcount(v&s)>=limit)return false;
        return true;
    }
    void enumerateY(const Bag &bag){
        ++st.labelled;
        for(int i=0;i<f;++i)nbr[i]=forest[i];
        int t=0;
        for(int i=0;i<bag.size;i++)for(int k=0;k<bag.g[i].copies;++k){
            U u=bag.g[i].contacts;
            nbr[f+t]=u;
            options[t]=0;
            for(int j=0;j<f;++j)if(u&bit(j))nbr[j]|=bit(f+t);
            for(int j=0;j<t;++j) if(possible(nbr[f+j],u)){
                options[j]|=bit(t); options[t]|=bit(j);
            }
            ++t;
        }
        assert(t==10);
        for(int i=0;i<10;++i)if(popcount(options[i])+popcount(nbr[f+i])<7)return;
        ++st.ready;
        makeGraph(low(10));
    }
    // Elegimos primero el vertice cuyo numero de vecinos candidatos
    // excede en menos a la demanda restante.
    void makeGraph(U left) {
        U open=0;
        for(int i=0;i<10;i++)if((left&bit(i)) && popcount(nbr[f+i])<7)open|=bit(i);
        if(!open){ inspect(); return; }
        int pivot=-1,slack=11;
        for(int i=0;i<10;i++)if(open&bit(i)){
            int d=popcount(options[i]&open)+popcount(nbr[f+i])-7;
            if(d<0)return;
            if(d<slack){pivot=i; slack=d;}
        }
        U neighbors=options[pivot]&open;
        int need=7-popcount(nbr[f+pivot]);
        for(U a=neighbors;a;a=(a-1)&neighbors)if(popcount(a)==need){
            nbr[f+pivot]|=a<<f;
            for(int i=0;i<10;++i)if(a&bit(i))nbr[f+i]|=bit(f+pivot);
            makeGraph(open^bit(pivot));
            for(int i=0;i<10;++i)if(a&bit(i))nbr[f+i]^=bit(f+pivot);
            nbr[f+pivot]^=a<<f;
        }
    }
    // Buscar un solo S de siete con exceso no negativo y un 4-core
    // en su complemento, suprimiendo un vertice de cada vez.
    bool witness(U s,int start,int remaining,int psi)const {
        if(remaining){
            for(int v=start; v<=f+10-remaining; ++v){
                int delta=popcount(s&nbr[v])-1-(v>=f);
                if(witness(s|bit(v),v+1,remaining-1,psi+delta))return true;
            }
            return false;
        }
        if(psi<0)return false;
        U rest=low(f+10)^s;
        while(rest){
            U tmp=rest;
            while(tmp && popcount(nbr[countr_zero(tmp)]&rest)>=4)tmp&=tmp-1;
            if(!tmp){
                int twice=0;
                for(int i=0;i<f+10;++i){
                    if(s&bit(i))twice+=popcount(nbr[i]&s);
                    if(rest&bit(i))assert(popcount(nbr[i]&rest)>=4);
                }
                assert(!(s&rest) && popcount(s)==7 && twice>=2*(7+popcount(s>>f)));
                return true;
            }
            rest^=bit(countr_zero(tmp));
        }
        return false;
    }
    void inspect(){
        ++st.graphs;
        for(int i=0;i<f+10;++i){
            assert(popcount(nbr[i])==6+(i>=f) && !(nbr[i]&bit(i)));
            for(int j=0;j<i;++j)assert(bool(nbr[i]&bit(j))==bool(nbr[j]&bit(i)));
        }
        if(witness(0,0,7,0)){++st.rejected;return;}
        cout<<"SURVIVOR "<<label;
        for(int i=0;i<f+10;i++)cout<<' '<<nbr[i];
        cout<<endl;
        exit(1);
    }
};

int main(){
    cout<<"f forests started prefixes labelled ready graphs rejected\n";
    Stats st;
    for(int f=9;f<=15;f++){
        for(int p=0;4*p<=f;p++)for(int s=0;4*(s+p)<=f;s++)
        for(int a=0;3*a<=f-4*(p+s);a++)for(int e=0;2*e<=f-4*(p+s)-3*a;e++){
            Search q(st);
            q.component('4',4,p); q.component('S',4,s);
            q.component('3',3,a); q.component('2',2,e);
            q.component('1',1,f-4*(p+s)-3*a-2*e);
            assert(q.f==f);
            auto prior=st;
            q.run();
            if(st.labelled!=prior.labelled)
                cout<<q.label<<" labelled "<<st.labelled-prior.labelled<<" ready "
                    <<st.ready-prior.ready<<" graphs "<<st.graphs-prior.graphs<<endl;
        }
        cout<<f<<" cumulative "; st.show();
    }
    assert(st.forests==395 && st.graphs==st.rejected);
    cout<<"No survivor\n";
}
