// A50. Raices de P72 con cinco puntas independientes, g=h=0, m>=13.
// g++ -std=c++20 -O3 -march=native pruebas/audit73.cpp -o datos/audit73.bin
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
constexpr int depth=13, N=1<<depth, D=2366;
constexpr U bit(int i){return U(1)<<i;}
constexpr U first(int n){return bit(n)-1;}
using Options=bitset<D>; // Solo se indexan vecindades de dos a cinco vertices.
vector<U> row;
Options eq[N][6], geq[N][7], start[depth+1];
uint64_t visited=0, nodes[depth+1]{}, expanded[depth+1]{};
int maxgap=0;
void prepare(){
    for(U x=0;x<N;++x)if(popcount(x)>=2 && popcount(x)<=5){
        int ix=row.size(); row.push_back(x);
        for(int k=0;k<=depth;k++)if(x<bit(k))start[k].set(ix);
        for(U a=0;a<N;++a)eq[a][popcount(x&a)].set(ix);
    }
    assert(row.size()==D);
    for(U a=0;a<N;++a)for(int r=5;r>=0;--r)
        geq[a][r]=geq[a][r+1]|eq[a][r];
}
struct State {
    int k=7, gap[2]{}, contact[2][depth]{};
    U adj[depth]{}, taken[2]{};
    void root(int a,int b){
        assert((a==3 && b==1)||(a==2 && b==2));
        gap[0]=1+a;gap[1]=1+b;
        for(int i=0;i<7;i++){
            adj[i]=i<2?(first(7)^bit(i)):3;
            contact[0][i]=i<2?3-a:3;
            contact[1][i]=i<2?3-b:3;
        }
    }
    State child(int side,U x)const{
        State a=*this;
        a.adj[k]=x;
        a.taken[side]|=bit(k);
        a.contact[side][k]=3;
        a.contact[1-side][k]=5-popcount(x);
        for(int i=0;i<k;++i)if(x&bit(i)){
            a.adj[i]|=bit(k);
            --a.contact[side][i];
        }
        ++a.gap[side];++a.k;
        return a;
    }
};
using Tasks=array<vector<Options>,2>;
struct Problem {
    const State &g;
    const U all;
    Options pool[2];
    Tasks tasks;
    int score[2][N], edges[N];
    explicit Problem(const State &state):g(state),all(first(state.k)){}
    int degree(int side,int i,U a) const {
        return g.contact[side][i]+popcount(a&g.adj[i]);
    }
    static int limit(int sizeMinusM){return max(0,2*sizeMinusM-1);}
    // Si L+A es 3-degenerado, cualquier parte de A que no se pueda
    // pelar con L fijo debe ser evitada por algun vertice de grado tres de L.
    void peel(int z,U a){
        while(a){
            int i=0;
            while(i<g.k && (!(a&bit(i)) || degree(z,i,a)>=4))++i;
            if(i==g.k) {tasks[z].push_back(eq[a][0]);return;}
            a^=bit(i);
        }
    }
    bool density(){
        edges[0]=score[0][0]=score[1][0]=0;
        for(U a=1;a<=all;++a){
            int v=bit_width(a)-1;
            U sub=a^bit(v);
            edges[a]=edges[sub]+popcount(sub&g.adj[v]);
            int k=popcount(a);
            if(k>=3 && edges[a]>3*k-6)return false;
            if(k>=2){
                int maxHit=3*k-3-edges[a]+(k==13); // 14 puede ser m+1.
                if(maxHit<5){
                    assert(maxHit>=0);
                    for(auto &p:pool)p&=~geq[a][maxHit+1];
                }
            }
            for(int z=0;z<2;z++){
                score[z][a]=score[z][sub]+degree(z,v,sub)-3;
                int rel=k-g.gap[z];
                if(score[z][a]>limit(rel))return false;
                // Un candidato del otro lado aporta 5 - |N fuera de a|.
                int out=score[z][a]+2-limit(rel+1);
                if(out>5)return false;
                if(out>0)pool[1-z]&=geq[all^a][out];
            }
        }
        return true;
    }
    // Un indice de cruce denota vertices ya pelados. Al omitir todos
    // los del mismo lado el candidato era de grado tres en el resto inicial.
    void tips(int z){
        int b=g.gap[1-z]-popcount(g.taken[1-z])-1;
        U tips=first(7)^3;
        Options forbidden=(eq[3][0]&~geq[tips][b+3]) |
                           (eq[3][1]&~geq[tips][b+1]) |
                           (eq[3][2]&eq[tips][0]);
        pool[z]&=~(eq[g.taken[z]][0]&forbidden);
    }
    // El enlace de cada bajo admite un bosque. Detectar ciclos al
    // insertar sucesivamente aristas entre sus vecinos.
    bool forest(U vertices) const {
        U cc[depth];
        for(int i=0;i<g.k;i++)cc[i]=bit(i);
        for(int i=0;i<g.k;i++)if(vertices&bit(i))
        for(int j=0;j<i;j++)if(vertices&bit(j)&g.adj[i]){
            if(cc[i]==cc[j])return false;
            U join=cc[i]|cc[j];
            for(int k=0;k<g.k;k++)if(join&bit(k))cc[k]=join;
        }
        return true;
    }
    bool frame(int z,U a,U q,U top,U leaf){
        int t=1-z;
        for(int i=0;i<g.k;i++)if(top&bit(i)){
            if(!forest(top&g.adj[i]))return false;
            for(int x=0;x<g.k;x++)if((leaf&bit(x)) && !(g.adj[x]&bit(i)))
                pool[t]&=~(eq[q][2]&eq[bit(i)][1]&eq[bit(x)][0]);
            for(int j=0;j<i;++j)if(top&bit(j)&g.adj[i]){
                U edge=bit(i)|bit(j);
                if(leaf&~(g.adj[i]|g.adj[j]))return false;
                pool[z]&=~(eq[a][0]&eq[edge][0]);
                if(!(top&g.adj[i]&g.adj[j]))tasks[t].push_back(eq[q][2]&eq[edge][2]);
            }
        }
        return true;
    }
    bool pairs(int z,U a,U q,U p,U six,U leaf){
        for(int i=0;i<g.k;i++)if(six&bit(i)){
            U w=p&g.adj[i];
            for(int j=0;j<i;j++)if(six&bit(j)&g.adj[i]){
                U common=g.adj[j]&w, pair=bit(i)|bit(j);
                int b=popcount(common);
                if(!b)continue;
                if(b>5)return false;
                for(int x=0;x<g.k;x++)if(leaf&bit(x)){
                    int hit=popcount(pair&g.adj[x]), absent=popcount(common&~g.adj[x]);
                    if(hit==0 && (b>=3 || absent))return false;
                    if(hit==1 && absent>=2)return false;
                }
                Options bad=eq[pair][0];
                if(b<3)bad&=~eq[common][b];
                bad|=eq[pair][1]&~geq[common][b-1];
                pool[z]&=~(eq[a][0]&bad);
            }
            for(int j=0;j<g.k;j++)if(w&bit(j))
            for(int l=0;l<j;l++)if(w&bit(l)){
                U possible=six&g.adj[i]&g.adj[j]&g.adj[l];
                if(!possible)tasks[1-z].push_back(eq[q][3]&eq[bit(i)|bit(j)|bit(l)][3]);
            }
        }
        return true;
    }
    bool triples(int t,U q,U p,U seven,int r){
        for(int i=0;i<g.k;i++)if(seven&bit(i)){
            U contact=g.adj[i]&p;
            if(popcount(contact)<3)continue;
            if(r>3)return false;
            for(U w=contact;w;w=(w-1)&contact)if(popcount(w)==3){
                U choices=seven&g.adj[i];
                for(int j=0;j<g.k;j++)if(w&bit(j))choices&=g.adj[j];
                if(!choices)tasks[t].push_back(eq[q][4]&eq[bit(i)|w][4]);
            }
        }
        return true;
    }
    bool split(int z,U a,int r){
        int t=1-z;
        U q=all^a,leaf=0,p=0,six=0,seven=0;
        for(int i=0;i<g.k;i++){
            if(a&bit(i)){
                int d=degree(z,i,a);
                if(d<3)return false;
                if(d==3)leaf|=bit(i);
            }else{
                int d=degree(t,i,q);
                if(d<5)return false;
                if(d==5)p|=bit(i);
                if(d==6)six|=bit(i);
                if(d==7)seven|=bit(i);
            }
        }
        if(!leaf)tasks[z].push_back(eq[a][0]);
        pool[t]&=geq[q][2];
        if(r==1)return frame(z,a,q,p,leaf);
        for(int i=0;i<g.k;i++)if((p&bit(i)) && (g.adj[i]&p))return false;
        pool[t]&=~(eq[q][2]&geq[p][1]);
        if(r==2)return pairs(z,a,q,p,six,leaf);
        for(int i=0;i<g.k;i++){
            int b=popcount(g.adj[i]&p);
            if((six&bit(i)) && b>1)return false;
        }
        pool[t]&=~(eq[q][3]&geq[p][2]);
        if(r>=4)pool[t]&=~(eq[q][4]&geq[p][3]);
        return triples(t,q,p,seven,r);
    }
    bool analyze(){
        assert(g.k==g.gap[0]+g.gap[1]+1);
        for(int i=0;i<g.k;i++){
            assert(g.contact[0][i]+degree(1,i,all)==8);
            assert(!(g.adj[i]&bit(i)));
            for(int j=0;j<i;j++)assert(bool(g.adj[i]&bit(j))==bool(g.adj[j]&bit(i)));
        }
        U rem=all;
        while(rem){
            int i=0;
            while(i<g.k && (!(rem&bit(i)) || popcount(rem&g.adj[i])>=4))++i;
            if(i==g.k)break;
            rem^=bit(i);
        }
        if(rem && popcount(rem)<=10)return false;
        for(int z=0;z<2;z++){
            pool[z]=start[g.k];
            tips(z);
            tasks[z].push_back(start[g.k]);
            for(int i=0;i<g.k;i++){
                assert(g.contact[z][i]>=0 && g.contact[z][i]<=3);
                if(!g.contact[z][i])pool[z]&=eq[bit(i)][0];
            }
        }
        if(!density())return false;
        for(U a=0;a<=all;++a)for(int z=0;z<2;z++){
            int r=g.gap[z]-popcount(a);
            if((r>=0 && score[z][a]==0)||score[1-z][all^a]>0)peel(z,a);
            if(r>0 && score[z][a]==0 && !split(z,a,r))return false;
        }
        return true;
    }
};
void scan(const State &g){
    if(++visited>2000000){cout<<"INCONCLUSIVE budget"<<endl;exit(2);}
    maxgap=max({maxgap,g.gap[0],g.gap[1]});
    if(maxgap>9){cout<<"INCONCLUSIVE remainder"<<endl;exit(3);}
    ++nodes[g.k];
    Problem p(g);
    if(!p.analyze())return;
    Options select;
    int side=-1;
    size_t smallest=D+501;
    for(int z=0;z<2;z++)for(const Options &task:p.tasks[z]){
        Options candidates=p.pool[z]&task;
        size_t count=candidates.count();
        if(count==0)return;
        count+=g.gap[z]>=5?500:0;
        if(count<smallest){
            side=z;select=candidates;smallest=count;
        }
    }
    assert(side>=0);
    ++expanded[g.k];
    if(g.k==depth){
        cout<<"SURVIVOR "<<g.k<<" "<<g.gap[0]<<" "<<g.gap[1]<<endl;
        for(int v=0;v<g.k;v++)
            cout<<v<<" "<<g.adj[v]<<" "<<g.contact[0][v]<<" "<<g.contact[1][v]<<endl;
        exit(1);
    }
    for(size_t ix=0;ix<D && row[ix]<bit(g.k);++ix)if(select.test(ix))scan(g.child(side,row[ix]));
}
void run(int a,int b){
    visited=maxgap=0;
    for(int i=0;i<=depth;i++)nodes[i]=expanded[i]=0;
    State g;
    g.root(a,b);
    cout<<"Root "<<a<<" "<<b<<endl;
    scan(g);
    if(!nodes[8]){cout<<"INCONCLUSIVE root"<<endl;return exit(4);}
    cout<<"Order  visited  pass"<<endl;
    for(int i=7;i<=depth;i++)cout<<i<<" "<<nodes[i]<<" "<<expanded[i]<<endl;
    cout<<"Total "<<visited<<", max gap "<<maxgap<<", no survivor at "<<depth<<endl;
}
int main(){
    prepare();
    run(3,1);
    run(2,2);
}
