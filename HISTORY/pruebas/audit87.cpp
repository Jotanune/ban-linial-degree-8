// A57-A58. Segunda implementacion par, F=-f en notacion de P87.
// g++ -std=c++20 -O3 -march=native pruebas/audit87.cpp -o datos/audit87.bin
// Argumentos: 87 1, 87 2, 87 3, 88 pair, 88 diamond, 89.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using I=int8_t;
constexpr int K=15,N=1<<K;
constexpr U bit(int i){return U(1)<<i;}
constexpr U first(int n){return bit(n)-1;}
constexpr int pc(U x){return popcount(x);}
constexpr int b(int j){return max(2*j,0);}
constexpr int B(int j){return b(j);}
template<class F> void each(U a,F f){
    for(;a;a&=a-1)f(countr_zero(a));
}
struct Case {
    int id,cut,priority,base;
    bool use89;
} mode;
struct Move {
    U n;
    int d;
};
struct Data {
    int k=0, gap[2]{}, F[2]{};
    U adj[K]{};
    int left[2][K]{};
    U all()const{return first(k);}
    void link(int i,int j){adj[i]|=bit(j);adj[j]|=bit(i);}
    void init(int id,int a){
        if(id==87){
            k=6;gap[0]=gap[1]=3;
            for(int i=0;i<3;i++)for(int j=i+1;j<5;j++)link(i,j);
            link(5,0);
            if(a==1){link(5,1);link(5,2);}
            else if(a==2){link(5,1);link(5,3);}
            else {link(5,3);link(5,4);}
            for(int i=0;i<k;i++)left[1][i]=6-pc(adj[i]);
        }else if(id==88 && a==1){
            k=8;gap[0]=gap[1]=4;
            // c,d,e,i,j,p,x,y
            for(int i=0;i<3;i++)for(int j=i+1;j<5;j++)link(i,j);
            link(5,3);link(5,4);
            for(int v:{0,1,5})link(6,v);
            for(int v:{2,3,4,5})link(7,v);
            int contacts[8]={1,1,2,2,2,2,3,1};
            copy(contacts,contacts+8,left[1]);
        }else if(id==88){
            // 0,1 centros; 2,3 puntas; 4 padre; 5,6 testigos.
            k=7;gap[0]=5;gap[1]=2;F[1]=-1;
            link(0,1);
            for(int i:{2,3})for(int j:{0,1,4})link(i,j);
            link(5,3);link(5,4);link(6,2);link(6,4);
            for(int i=0;i<k;i++)left[1][i]=3;
        }else{
            // 0,1,2 triangulo; 3 siete; 4 padre; 5 testigo.
            k=6;gap[0]=4;gap[1]=2;F[1]=-1;
            for(int i=0;i<4;i++)for(int j=0;j<i;j++)link(i,j);
            link(4,0);link(4,3);link(4,5);link(3,5);
            for(int i=0;i<k;i++)left[1][i]=i==0?2:3;
        }
        for(int i=0;i<k;i++)left[0][i]=8-pc(adj[i])-left[1][i];
        mode={id,id==88?14:15,id==88?10:7,k,false};
    }
    Data child(int side, Move m) const{
        Data r=*this;
        r.gap[side]++;r.F[side]+=3-m.d;
        r.left[side][k]=m.d;
        r.left[1-side][k]=8-m.d-pc(m.n);
        each(m.n,[&](int i){r.link(i,k);--r.left[side][i];});
        ++r.k;
        return r;
    }
    int degree(int side,int i,U p) const{return left[side][i]+pc(adj[i]&p);}
    U blocked(int side,U a) const {
        // Pelado simultaneo. side negativo indica el inducido solo.
        for(;;){
            U next=0;
            each(a,[&](int i){
                int d=pc(a&adj[i])+(side<0?0:left[side][i]);
                if(d>3)next|=bit(i);
            });
            if(next==a)return a;
            a=next;
        }
    }
};
struct Request {
    int side,d;
    U part,fixed,avoid=0;
    bool ok(Move m)const{
        int degree=m.d+pc(m.n&part);
        return !(avoid&m.n) && (fixed&~m.n)==0 && (d==0?degree<=3:degree==d);
    }
};
struct Peak {
    int z,r;
    U a,q,leaf,p,f,s;
    vector<U> triangles;
    vector<pair<U,U>> common;
    vector<U> edges;
};
// Para todo Q, maximizamos f(S)+signo*|Q inter S| sobre S.
// Al incorporar un bit quedan las dos opciones del bit de S.
template<int sign> void envelope(I *f,int k){
    for(U step=1;step<bit(k);step*=2)for(U st=0;st<bit(k);st+=2*step){
        I *x=f+st,*y=x+step;
        for(U j=0;j<step;j++){
            I a=x[j], b=y[j];
            x[j]=max(a,b);
            y[j]=max(a,I(b+sign));
        }
    }
}
// Se reutilizan las tablas cuando el nodo padre ya eligio las ramas.
I D[2][N],edges[N],hit[2][N],inside[N];
struct Local {
    const Data &g;
    const U all;
    vector<Peak> peaks;
    vector<Request> requests;
    explicit Local(const Data &g):g(g),all(g.all()){}
    bool density(){
        edges[0]=0;
        for(int z:{0,1}){
            D[z][0]=g.F[z];
            assert(-1<=g.F[z]&&g.F[z]<=0);
            if(g.F[z]>B(-g.gap[z]))return false;
        }
        for(U a=1;a<=all;++a){
            int i=bit_width(a)-1,k=pc(a);
            U p=a^bit(i);
            int add=pc(g.adj[i]&p);
            edges[a]=edges[p]+add;
            if(k>=3 && edges[a]>3*k-6+b(k-14))return false;
            for(int z:{0,1}){
                D[z][a]=D[z][p]+add+g.left[z][i]-3;
                if(D[z][a]>B(k-g.gap[z]))return false;
            }
        }
        return true;
    }
    void bounds(){
        // Para una retirada de grado d en z se exige
        // d+|Q inter S| >= D_z(S)+3-B(|S|-a_z-1)
        // d+|Q inter S| >= D_t(~S)+5-B(|~S|+1-a_t).
        for(U a=0;a<=all;++a){
            int k=pc(a);
            for(int z:{0,1}){
                int t=1-z;
                hit[z][a]=max(D[z][a]+3-B(k-g.gap[z]-1),
                              D[t][all^a]+5-B(g.k-k+1-g.gap[t]));
            }
            inside[a]=k<2?-30:edges[a]-3*k+3-b(k+1-14);
        }
        envelope<-1>(hit[0],g.k);
        envelope<-1>(hit[1],g.k);
        envelope<1>(inside,g.k);
    }
    bool goodLeaf(const Peak &w,U ns) const {
        if(w.r==1){
            for(U edge:w.edges)if(!(ns&edge))return false;
        }else if(w.r==2){
            for(auto [edge,parents]:w.common){
                int c=pc(ns&edge),miss=pc(parents&~ns);
                if(c==0 && (mode.use89||pc(parents)>=4||miss))return false;
                if(c==1 && miss>1)return false;
            }
        }
        return true;
    }
    bool maximum(int z,U a,int r){
        const int t=1-z;
        Peak w{z,r,a,all^a,0,0,0,0,{},{},{}};
        for(int i=0;i<g.k;i++){
            if(a&bit(i)){
                int d=g.degree(z,i,a);
                if(d<3)return false;
                if(d==3)w.leaf|=bit(i);
            }else{
                int d=g.degree(t,i,w.q);
                if(d<5)return false;
                if(d==5)w.p|=bit(i);
                if(d==6)w.f|=bit(i);
                if(d==7)w.s|=bit(i);
            }
        }
        if(!w.leaf)requests.push_back({z,3,a,0});
        for(int i=0;i<g.k;i++)if(w.p&bit(i)){
            U nb=w.p&g.adj[i];
            if(r>1 && nb)return false;
            for(int j=0;j<i;j++)if(nb&bit(j)){
                U edge=bit(i)|bit(j);
                w.edges.push_back(edge);
                if(!(nb&g.adj[j]))requests.push_back({t,5,w.q,edge});
                if(mode.id>=89){
                    U common=nb&g.adj[j];
                    for(int l=0;l<g.k;l++)if((common&bit(l))&&(common&g.adj[l]))return false;
                }
            }
        }
        if(r==2){
            for(int i=0;i<g.k;i++)if(w.f&bit(i)){
                U p=w.p&g.adj[i];
                for(int j=0;j<i;j++)if(w.f&g.adj[i]&bit(j)){
                    U common=p&g.adj[j];
                    if(pc(common)>5)return false;
                    if(common)w.common.push_back({bit(i)|bit(j),common});
                }
                for(U q=p;q;q=(q-1)&p)if(pc(q)==2){
                    U companion=w.f&g.adj[i];
                    each(q,[&](int v){companion&=g.adj[v];});
                    if(!companion)requests.push_back({t,6,w.q,bit(i)|q});
                }
            }
        }
        if(r>=3){
            for(int i=0;i<g.k;i++){
                U p=w.p&g.adj[i];
                if((w.f&bit(i)) && pc(p)>1)return false;
                if(w.s&bit(i)){
                    if(r==4 && pc(p)>2)return false;
                    for(U q=p;q;q=(q-1)&p)if(pc(q)==3){
                        U companion=w.s&g.adj[i];
                        each(q,[&](int v){companion&=g.adj[v];});
                        if(!companion)requests.push_back({t,7,w.q,bit(i)|q});
                    }
                }
            }
            if(r==3 && mode.id>=89){
                for(int i=0;i<g.k;i++)if(w.f&bit(i))
                for(int j=0;j<i;j++)if(w.f&g.adj[i]&bit(j))
                for(int l=0;l<j;l++)if(w.f&g.adj[i]&g.adj[j]&bit(l)){
                    U tri=bit(i)|bit(j)|bit(l);
                    U forced=0;
                    for(int v=0;v<g.k;v++)if((w.q^tri)&bit(v)){
                        int h=g.degree(t,v,w.q^tri);
                        if(h<4)return false;
                        if(h==4){
                            if(w.f&bit(v))return false; // diamante
                            forced|=bit(v);
                        }
                    }
                    if(mode.use89){
                        if(forced)return false;
                        w.triangles.push_back(tri);
                    }
                    bool seen=false;
                    for(int v=0;v<g.k;v++)if((w.leaf&bit(v))&&!(g.adj[v]&tri)){
                        if(forced&~g.adj[v])return false;
                        seen=true;
                    }
                    if(!seen)requests.push_back({z,3,a,forced,tri});
                }
            }
        }
        for(int i=0;i<g.k;i++)if(w.leaf&bit(i))
            if(!goodLeaf(w,g.adj[i]))return false;
        peaks.push_back(move(w));
        return true;
    }
    bool follows(int side,Move m) const{
        for(auto &w:peaks)if(w.z==side){
            int v=m.d+pc(m.n&w.a);
            if(v<3)return false;
            if(v==3 && !goodLeaf(w,m.n))return false;
        }else{
            int v=m.d+pc(m.n&w.q);
            if(v<5)return false;
            if(v==5){
                U parents=m.n&w.p;
                if(w.r>1 && parents)return false;
                if(w.r==1)for(int i=0;i<g.k;i++)if(parents&bit(i))
                    if(w.leaf&~m.n&~g.adj[i])return false;
            }
            if(w.r>=3 && v==6 && pc(m.n&w.p)>1)return false;
            if(w.r==4 && v==7 && pc(m.n&w.p)>2)return false;
            for(U tri:w.triangles)if(v-pc(m.n&tri)<5)return false;
        }
        return true;
    }
    bool choose(int &side,vector<Move>& options){
        assert(g.k==g.gap[0]+g.gap[1]);
        for(int i=0;i<g.k;i++){
            assert(g.left[0][i]>=0 && g.left[1][i]>=0);
            assert(g.left[0][i]+g.left[1][i]+pc(g.adj[i])==8);
            assert(!(g.adj[i]&bit(i)));
            for(int j=0;j<i;j++)assert(bool(g.adj[i]&bit(j))==bool(g.adj[j]&bit(i)));
        }
        if(mode.id!=88){
            U q=g.blocked(-1,all);
            if(q && pc(q)<=11)return false;
        }
        if(!density())return false;
        for(int z:{0,1}){
            set<U> residual={0};
            int maxr=mode.id==88?0:4;
            for(U a=0;a<=all;++a){
                int r=g.gap[z]-pc(a);
                if(r>=1 && r<=maxr && D[z][a]==0 && !maximum(z,a,r))return false;
                if((r>=1 && D[z][a]==0) || D[1-z][all^a]>0){
                    U q=g.blocked(z,a);
                    if(q)residual.insert(q);
                }
            }
            for(U q:residual)requests.push_back({z,0,q,0});
        }
        bounds();
        vector<Move> pool[2];
        for(int z:{0,1}){
            U free=0;
            for(int i=0;i<g.k;i++)if(g.left[z][i])free|=bit(i);
            for(U n=free;n;n=(n-1)&free){
                if(inside[n]>0 || hit[z][n]>3 || pc(n)>6)continue;
                for(int d=max(3+g.F[z],int(hit[z][n]));d<=3;d++){
                    int cross=8-d-pc(n);
                    if(cross<0 || cross>3-g.F[1-z])continue;
                    if(follows(z,{n,d}))pool[z].push_back({n,d});
                }
            }
            if(pool[z].empty())return false;
        }
        size_t best=1000000;
        for(auto r:requests){
            size_t size=0;
            for(auto m:pool[r.side])size+=r.ok(m);
            if(size==0)return false;
            if(g.gap[r.side]>=mode.priority)size+=50000;
            if(size<best){
                best=size;
                side=r.side;
                options.clear();
                for(auto m:pool[side])if(r.ok(m))options.push_back(m);
            }
        }
        assert(side>=0 && options.size());
        return true;
    }
};
// Simetrias solo de filas iniciales. En cada grupo de
// gemelos se codifica el numero de contactos del candidato.
void quotient(const Data& g,vector<Move>& moves){
    if(mode.id==88 || moves.size()<2)return;
    vector<U> parts;
    U unseen=first(mode.base);
    while(unseen){
        int i=countr_zero(unseen);
        U cc=bit(i);unseen^=cc;
        each(unseen,[&](int j){
            if(g.left[0][i]!=g.left[0][j] || g.left[1][i]!=g.left[1][j])return;
            if((g.adj[i]^g.adj[j])&~(bit(i)|bit(j)))return;
            cc|=bit(j);unseen^=bit(j);
        });
        if(pc(cc)>1)parts.push_back(cc);
    }
    if(parts.empty())return;
    set<uint64_t> seen;
    vector<Move> kept;
    for(auto m:moves){
        U n=m.n;
        uint64_t key=m.d;
        for(U group:parts){
            key=key*8+pc(n&group);
            n&=~group;
        }
        if(seen.insert((key<<K)+n).second)kept.push_back(m);
    }
    moves.swap(kept);
}
uint64_t nodes[K+1]{},pass[K+1]{},total=0,as2=0;
int maxgap=0;
void scan(const Data &g){
    if(++total>3000000){cerr<<"INCONCLUSIVE budget\n";exit(2);}
    maxgap=max({maxgap,g.gap[0],g.gap[1]});
    if(maxgap>9){cerr<<"INCONCLUSIVE size\n";exit(3);}
    ++nodes[g.k];
    vector<Move> options;
    int side=-1;
    {
        Local problem(g);
        if(!problem.choose(side,options))return;
    }
    ++pass[g.k];
    if(g.k==mode.cut){
        cerr<<"SURVIVOR "<<g.k<<" "<<g.gap[0]<<" "<<g.gap[1]<<"\n";
        for(int i=0;i<g.k;i++)cerr<<i<<" "<<g.adj[i]<<" "<<g.left[0][i]<<" "<<g.left[1][i]<<"\n";
        exit(1);
    }
    quotient(g,options);
    for(auto m:options){
        as2+=(m.d==2);
        scan(g.child(side,m));
    }
}
int main(int argc,char **argv){
    if(argc<2)return 4;
    int id=atoi(argv[1]),a=0;
    if(id==87){
        if(argc!=3)return 4;
        a=atoi(argv[2]);
        if(a<1 || a>3)return 4;
    }else if(id==88){
        if(argc!=3)return 4;
        if(string(argv[2])=="pair")a=1;
        else if(string(argv[2])=="diamond")a=2;
        else return 4;
    }else if(id!=89 || argc!=2)return 4;
    Data g;
    g.init(id,a);
    cout<<"P"<<id;
    if(argc==3)cout<<" "<<argv[2];
    cout<<"\norder visited pass"<<endl;
    scan(g);
    if(nodes[mode.base+1]==0){cerr<<"INCONCLUSIVE root\n";return 5;}
    for(int k=mode.base;k<=mode.cut;k++)cout<<k<<" "<<nodes[k]<<" "<<pass[k]<<"\n";
    cout<<"exhausted "<<total<<" maxgap "<<maxgap<<" second-degree moves "<<as2<<endl;
    return 0;
}
