// P51. Verificador de la incidencia entre F y Y. Sólo usa aritmética entera.
// g++ -O3 -march=native -std=c++20 pruebas/forest58.cpp -o datos/forest58
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Mask = uint32_t;
constexpr Mask bit(int i) { return Mask(1)<<i; }
constexpr Mask allY = bit(10)-1;
#define FORBIT(i,M) for (Mask t_##i=(M), i; t_##i && ((i=countr_zero(t_##i)),true); t_##i &= t_##i-1)
constexpr int maxF=15;
struct Forest {
    int f=0, b=0;
    string name;
    Mask adj[maxF]{}, comp[maxF]{}, col[maxF]{}, row[10]{}, yedge[10]{}, possible[10]{};
    int left[maxF]{}, len[maxF]{}, required[maxF]{};
    bool twin[maxF]{}, repeat[maxF]{};
    vector<Mask> sets[11];
    vector<int> top[maxF+1];
    uint64_t nodes=0, matrices=0, complete=0;
    void edge(int i,int j) {adj[i]|=bit(j);adj[j]|=bit(i);}
    // 1,2,3,4 denotan caminos, s = K1,3. Primero los extremos.
    Forest(string pattern):name(pattern) {
        char prev=0;
        for(char c:name){
            int n=(c=='s'?4:c-'0');
            assert(f+n<=maxF);
            if(n>=2)twin[f+1]=true;
            if(n==2)edge(f,f+1);
            if(n==3){edge(f,f+2);edge(f+1,f+2);}
            if(c=='4'){edge(f,f+2);edge(f+2,f+3);edge(f+3,f+1);}
            if(c=='s'){twin[f+2]=true;for(int u=0;u<3;u++)edge(f+u,f+3);}
            for(int i=f;i<f+n;i++){
                comp[i]=(bit(n)-1)<<f;
                left[i]=f;len[i]=n;repeat[i]=(prev==c);
                required[i]=6-popcount(adj[i]);
            }
            f+=n;
            prev=c;
        }
        b=35-2*f-int(name.size());
        for(Mask u=0;u<=allY;u++)sets[popcount(u)].push_back(u);
    }
    // Cota necesaria sobre una columna N_F(y).
    bool eligible(Mask m) const{
        int r=popcount(m);
        if(r>7 || r<7-b)return false;
        int sigma=0,prior=10;
        FORBIT(i,m){
            sigma+=required[i]-1;
            Mask c=m&comp[i];
            if(popcount(c)>2)return false;
            if(int(i)==countr_zero(c)&&popcount(c)==2){
                int j=countr_zero(c^bit(i));
                int path=(adj[i]&bit(j))?2:(adj[i]&adj[j])?3:4;
                if(path+prior<7)return false;
                prior=min(prior,path);
            }
        }
        return sigma<=20+r;
    }
    // Máximo tamaño posible de una columna con prefijo dado.
    void prepare(){
        top[f].resize(bit(f));
        for(Mask m=0;m<bit(f);m++)top[f][m]=eligible(m)?popcount(m):-1;
        for(int p=f-1;p>=0;p--){
            top[p].resize(bit(p));
            for(Mask m=0;m<bit(p);m++)top[p][m]=max(top[p+1][m],top[p+1][m|bit(p)]);
        }
    }
    // Regla P49. Los contactos comunes pertenecen a F.
    bool compatible(int i,int j) const{
        Mask common=row[i]&row[j];
        int n=popcount(common);
        if(n<3)return true;
        if(n>3)return false;
        Mask used=0, across=allY;
        FORBIT(v,common){
            if(adj[v]&(used|row[i]|row[j]))return false;
            used|=adj[v];
            across&=col[v];
        }
        return popcount(across)==2;
    }
    // Si ij es arista, los cinco vértices i,j y tres de F dan a lo sumo seis aristas.
    bool edgeAllowed(int i,int j) const{
        Mask c=row[i]&row[j], u=row[i]|row[j];
        if(popcount(c)>2)return false;
        if(popcount(c)==2){
            Mask seen=0;
            FORBIT(v,c){
                if(adj[v]&(u|seen))return false;
                seen|=adj[v];
            }
        }
        FORBIT(v,c){
            Mask d=adj[v]&u;
            if(popcount(d)>=2)return false;
            FORBIT(w,d)if(adj[w]&u&~bit(v))return false;
        }
        return true;
    }
    bool fill(int p){
        nodes++;
        Mask must=0,cant=0,same=0;
        int total=0;
        for(int i=0;i<10;i++){
            int hi=top[p][row[i]];
            if(hi<0)return false;
            total+=hi;
            if(p<f){
                if(top[p+1][row[i]]<0)must|=bit(i);
                if(top[p+1][row[i]|bit(p)]<0)cant|=bit(i);
                if(i && row[i]==row[i-1])same|=bit(i);
            }
            possible[i]=0;
            for(int j=0;j<10;j++)if(i!=j && edgeAllowed(i,j))possible[i]|=bit(j);
            if(hi+popcount(possible[i])<7)return false;
        }
        if(total<70-2*b)return false;
        if(p==f){
            matrices++;
            return finish(0);
        }
        for(Mask m:sets[required[p]]){
            if((m&cant)||(must&~m)||(m&same&~(m<<1)))continue;
            if(twin[p] && earlier(m,col[p-1]))continue;
            if(repeat[p] && earlier(m,col[p-len[p]])){
                bool tied=true;
                for(int s=left[p];s<p;s++)if(col[s]!=col[s-len[p]])tied=false;
                if(tied)continue;
            }
            col[p]=m;
            FORBIT(i,m)row[i]|=bit(p);
            bool ok=true;
            FORBIT(i,m){
                for(int j=0;j<10;j++)if(j!=int(i) && !compatible(i,j)){ok=false;break;}
                if(!ok)break;
            }
            if(ok&&fill(p+1))return true;
            FORBIT(i,m)row[i]^=bit(p);
        }
        return false;
    }
    static bool earlier(Mask m,Mask n){
        return m!=n && (m&bit(countr_zero(m^n)));
    }
    bool finish(int i){
        if(i==10){complete++;return seven();}
        int d=7-popcount(row[i])-popcount(yedge[i]);
        if(d<0 || d>9-i)return false;
        Mask available=0;
        for(int j=i+1;j<10;j++)
            if((possible[i]&bit(j)) && popcount(row[j])+popcount(yedge[j])<7)available|=bit(j);
        for(Mask m:sets[d])if(!(m&~available)){
            yedge[i]|=m;
            FORBIT(j,m)yedge[j]|=bit(i);
            bool ok=true;
            // P46 en cinco vértices, tres de ellos en Y.
            FORBIT(j,m){
                FORBIT(k,(yedge[i]|yedge[j])&~(bit(i)|bit(j))){
                    Mask common=row[i]&row[j]&row[k];
                    if(popcount(common)>=2){ok=false;break;}
                    if(common && (yedge[i]&yedge[j]&bit(k))){
                        Mask two=(row[i]&row[j])|(row[i]&row[k])|(row[j]&row[k]);
                        if(popcount(two)>=2){ok=false;break;}
                    }
                }
                if(!ok)break;
            }
            if(ok&&finish(i+1))return true;
            FORBIT(j,m)yedge[j]^=bit(i);
            yedge[i]^=m;
        }
        return false;
    }
    bool seven() const {
        Mask a[25]{};
        for(int i=0;i<f;i++)a[i]=adj[i]|(col[i]<<f);
        for(int i=0;i<10;i++)a[i+f]=row[i]|(yedge[i]<<f);
        const Mask lim=bit(f+10);
        for(int i=0;i<f+10;i++)assert(popcount(a[i])==6+(i>=f));
        // Recorre los subconjuntos de siete en orden creciente de máscara.
        for(Mask s=127;s<lim;){
            int excess=-7-popcount(s>>f);
            FORBIT(j,s)excess+=popcount(a[j]&s&(bit(j)-1));
            if(excess>=0){
                Mask B=(lim-1)^s;
                while(B){
                    Mask remove=0;
                    FORBIT(j,B)if(popcount(a[j]&B)<=3)remove|=bit(j);
                    if(!remove)return false;
                    B^=remove;
                }
            }
            Mask low=s&-s, next=s+low;
            s=next|(((next^s)/low)>>2);
        }
        cout<<"Sobrevive "<<name;
        for(int i=0;i<f+10;i++)cout<<" "<<a[i];
        cout<<endl;
        return true;
    }
};
uint64_t cases=0,expanded=0,matrices=0,complete=0;
bool listAll(int n,int high,string name){
    if(n==0){
        Forest q(name);
        cases++;
        if(q.b<0)return false;
        q.prepare();
        if(q.fill(0))return true;
        expanded+=q.nodes;
        matrices+=q.matrices;
        complete+=q.complete;
        cout<<name<<" "<<q.nodes<<" "<<q.matrices<<" "<<q.complete<<endl;
        return false;
    }
    for(int i=high;i>=0;i--){
        int size=min(4,i+1);
        if(n>=size && listAll(n-size,i,name+"1234s"[i]))return true;
    }
    return false;
}
int main(){
    for(int f=15;f>=9;f--)if(listAll(f,4,""))return 1;
    cout<<"Sin supervivientes. Total "<<cases<<" "<<expanded<<" "<<matrices<<" "<<complete<<endl;
}
