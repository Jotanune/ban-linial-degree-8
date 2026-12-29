// P54. Extensiones forzadas de conjuntos locales en J.
// g++ -std=c++20 -O3 -march=native pruebas/salto61.cpp -o datos/salto61
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Mask=uint32_t;
constexpr int MAX=13;
constexpr Mask bit(int i){return Mask(1)<<i;}
#define FORBIT(i,M) for(Mask t_##i=(M),i;t_##i&&((i=countr_zero(t_##i)),true);t_##i&=t_##i-1)
vector<Mask> sets[1<<MAX][9];

struct Check {
    int r, first, last; // primer exceso en el tamaño raíz y profundidad final
    Mask a[MAX]{};
    int w[MAX]{}, degree[7]{};
    int e[1<<MAX]{}, cost[1<<MAX]{};
    uint64_t tries[MAX+1]{}, passed[MAX+1]{};
    Check(int r_,int first_,int last_):r(r_),first(first_),last(last_){}

    int maxEdges(int k)const {
        return 3*k+min(-7,6-2*r);
    }
    int maxExcess(int k)const {
        if(k<r)return -1;
        if(k==r)return r==6?0:first;
        if(first==0 && k<=2*r-4)return 2*(k-r);
        return 2*(k-6)+(k>10);
    }

    // P22, P46 y los contactos obligatorios de un vértice exterior de grado tres.
    bool layer(Mask Q,Mask P)const {
        Mask L=0;
        FORBIT(i,Q){
            int d=popcount(a[i]&Q);
            if(d<w[i]+2)return false;
            if(d==w[i]+2)L|=bit(i);
        }
        Mask missing[21]{};
        int count=0;
        FORBIT(i,L){
            Mask D=a[i]&L;
            int extra=0;
            FORBIT(j,D){
                if(!(a[j]&D)){
                    extra++;
                    if(j<i)missing[count++]=bit(i)|bit(j);
                }
            }
            if(extra>3-w[i])return false;
            // El enlace de un bajo dentro de la capa baja es un bosque.
            while(D){
                Mask leaves=0;
                FORBIT(j,D)if(popcount(a[j]&D)<=1)leaves|=bit(j);
                if(!leaves)return false;
                D^=leaves;
            }
        }
        FORBIT(x,P^Q)if(popcount(a[x]&Q)==w[x]+2){
            Mask omitted=L&~a[x];
            FORBIT(i,omitted)if(a[i]&omitted)return false;
            int need=0;
            for(int j=0;j<count;j++)if(omitted&missing[j])need++;
            if(need>3-w[x])return false;
        }
        return true;
    }

    bool smallCore(Mask P)const {
        while(P){
            Mask leaves=0;
            FORBIT(i,P)if(popcount(a[i]&P)<4)leaves|=bit(i);
            if(!leaves)return popcount(P)<=10;
            P^=leaves;
        }
        return false;
    }

    bool extend(int n){
        assert(n>=7 && n<=last && last<=MAX);
        tries[n]++;
        Mask P=bit(n)-1,R=P;
        for(Mask s=1;s<=P;s++){
            Mask t=s&(s-1);
            int i=countr_zero(s), k=popcount(s);
            e[s]=e[t]+popcount(a[i]&t);
            cost[s]=cost[t]+w[i];
            int q=e[s]-cost[s];
            if(k>=3 && e[s]>3*k-6)return false;
            if(q<0)continue;
            if(q>maxExcess(k)||e[s]>maxEdges(k))return false;
            if(k==7&&q==2&&!layer(s,P))return false;
            if(k<popcount(R)){
                bool covered=false;
                FORBIT(j,P^s)if(popcount(a[j]&s)>=w[j]+2){covered=true;break;}
                if(!covered)R=s;
            }
        }
        if(smallCore(P))return false;
        passed[n]++;
        if(n>=last || n>=MAX){
            cout<<"Sobrevive "<<r<<" "<<first<<" "<<n;
            for(int i=0;i<n;i++)cout<<" "<<w[i]<<","<<a[i];
            cout<<endl;
            return true;
        }

        // R exige un vértice de fuera. El conjunto P conserva exceso no negativo.
        Mask full=0;
        for(int i=0;i<n;i++){
            int d=popcount(a[i]);
            assert(d<=w[i]+5);
            if(d==w[i]+5)full|=bit(i);
        }
        int q=e[P]-cost[P];
        for(int h=1;h<=3;h++){
            int end=min({maxEdges(n+1)-e[P],maxExcess(n+1)-q+h,h+5});
            for(int d=h+2;d<=end;d++){
                Mask pool=(d==h+2?R:P)&~full;
                for(Mask M:sets[pool][d]){
                    if(popcount(M&R)<h+2)continue;
                    w[n]=h;
                    a[n]=M;
                    FORBIT(i,M)a[i]|=bit(n);
                    if(extend(n+1))return true;
                    FORBIT(i,M)a[i]^=bit(n);
                }
            }
        }
        return false;
    }

    bool chooseWeights(int i,int amount){
        if(amount<0 || amount>3*(7-i))return false;
        if(i==7){
            // Máximo lexicográfico entre permutaciones con los mismos grados y pesos.
            for(int u=0;u<7;u++)for(int v=u+1;v<7;v++){
                if(degree[u]!=degree[v] || w[u]!=w[v])continue;
                Mask m=(a[u]^a[v])&~(bit(u)|bit(v));
                if(m && !(a[u]&bit(countr_zero(m))))return false;
            }
            return extend(7);
        }
        int lo=(i&&degree[i]==degree[i-1])?w[i-1]:1;
        int delta=(r==6?2:1+first);
        for(int h=lo;h<=min(3,degree[i]-delta);h++){
            w[i]=h;
            if(chooseWeights(i+1,amount-h))return true;
        }
        return false;
    }
    bool start7(){
        for(Mask g=0;g<bit(21);g++){
            int count=popcount(g);
            if(count>maxEdges(7))continue;
            fill_n(a,7,0);
            int k=0;
            for(int i=1;i<7;i++)for(int j=0;j<i;j++){
                if(g&bit(k)){
                    a[i]|=bit(j);a[j]|=bit(i);
                }
                k++;
            }
            bool sorted=true;
            for(int i=0;i<7;i++){
                degree[i]=popcount(a[i]);
                if(i && degree[i]<degree[i-1]){sorted=false;break;}
            }
            if(sorted && chooseWeights(0,count-first))return true;
        }
        return false;
    }

    // r=8. Un conjunto de cuatro, cinco vértices independientes y el siguiente z.
    bool outside(int i,Mask lower){
        if(i<9){
            for(Mask M=lower;M<=15;M++)if(popcount(M)>=3){
                a[i]=M;
                FORBIT(j,M)a[j]|=bit(i);
                if(outside(i+1,M))return true;
                FORBIT(j,M)a[j]^=bit(i);
            }
            return false;
        }
        int total=0;
        for(int j=0;j<9;j++)total+=popcount(a[j]);
        total/=2;
        if(total!=16 && total!=17)return false;
        for(int j=0;j<9;j++){
            w[j]=popcount(a[j])-2-(total==17 && j==3);
            if(w[j]<1||w[j]>3)return false;
        }
        a[9]=total==16?15:7;
        w[9]=popcount(a[9])-2;
        FORBIT(j,a[9])a[j]|=bit(9);
        if(extend(10))return true;
        FORBIT(j,a[9])a[j]^=bit(9);
        return false;
    }
    bool start10(){
        for(Mask g=0;g<64;g++){
            fill_n(a,10,0);
            int h=0;
            for(int i=1;i<4;i++)for(int j=0;j<i;j++){
                if(g&bit(h)){a[i]|=bit(j);a[j]|=bit(i);}
                h++;
            }
            if(outside(4,7))return true;
        }
        return false;
    }
    bool run(){
        cout<<"r="<<r<<" exceso inicial="<<(r==8?4:first)<<endl;
        if(r==8?start10():start7())return true;
        for(int i=(r==8?10:7);i<=last;i++)
            cout<<i<<" "<<tries[i]<<" "<<passed[i]<<endl;
        return false;
    }
};
int main(){
    for(Mask u=1;u<bit(MAX);u++)
        for(Mask v=u;v;v=(v-1)&u)if(popcount(v)<=8)
            sets[u][popcount(v)].push_back(v);
    if(Check(6,2,11).run())return 1;
    if(Check(7,1,12).run())return 1;
    if(Check(7,0,13).run())return 1;
    if(Check(8,0,11).run())return 1;
    cout<<"Sin supervivientes"<<endl;
}
