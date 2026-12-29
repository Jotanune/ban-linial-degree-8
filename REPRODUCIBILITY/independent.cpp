// Independent triangle verifier. No solver or precomputed input.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <cstdint>
using namespace std;
using M=unsigned;
int pc(M s){return popcount(s);}
void check(bool p){if(!p)throw runtime_error("invalid state or incomplete tree");}
struct Frame{
 int n=3,a[2]={1,2},f[2]={0,1};
 int d[2][15]={{3,3,3},{3,3,3}};
 M g[15]={6,5,3};
};
int eps;
array<uint64_t,16> nodes{},forks{};
int cap(int t){return max(0,2*t-eps)-eps*int(t>=-2&&t<=2+eps);}
int small(int t){return max(0,2*(t-14+eps)-eps);}
struct Row{int z,h;M q;};
struct Need{M block[2];};
// For every Q compute max_S(initial[S]+sign*|S intersect Q|).
void transform(vector<int>& v,int sign){
 for(unsigned b=1;b<v.size();b*=2)
  for(unsigned j=0;j<v.size();j+=2*b)
   for(unsigned i=j;i<j+b;i++){
    int x=v[i],y=v[i+b];
    v[i]=max(x,y);v[i+b]=max(x,y+sign);
   }
}
void visit(const Frame &p){
 int n=p.n;
 check(n<=15&&p.a[0]+p.a[1]+eps==n);
 M N=1u<<n,U=N-1;
 nodes.at(n)++;
 for(int z:{0,1})check(p.a[z]>=1&&p.a[z]<=10-eps&&0<=p.f[z]&&p.f[z]<=1);
 for(int i=0;i<n;i++){
  check(p.d[0][i]>=0&&p.d[1][i]>=0&&pc(p.g[i])+p.d[0][i]+p.d[1][i]==8);
  check(!(p.g[i]&(1u<<i))&&p.g[i]<=U);
  for(int j=0;j<i;j++)check(((p.g[i]>>j)&1)==((p.g[j]>>i)&1));
 }
 M k=U;
 while(k){
  M bad=0;
  for(M t=k;t;t&=t-1){int i=countr_zero(t);if(pc(p.g[i]&k)<4)bad|=1u<<i;}
  if(!bad){if(pc(k)<=11-eps)return;break;}
  k-=bad;
 }
 vector<int> edge(N),ex[2],lo[2];
 vector<M> rem[2];
 for(int z:{0,1}){ex[z].resize(N);ex[z][0]=-p.f[z];lo[z].resize(N);rem[z].resize(N);}
 for(int z:{0,1})check(-p.f[z]<=cap(-p.a[z]));
 for(M s=1;s<N;s++){
  int i=bit_width(s)-1; M t=s^(1u<<i); int b=pc(p.g[i]&t),l=pc(s);
  edge[s]=edge[t]+b;
  if(l>=3&&edge[s]>3*l-6+small(l))return;
  for(int z:{0,1}){
   ex[z][s]=ex[z][t]+p.d[z][i]+b-3;
   if(ex[z][s]>cap(l-p.a[z]))return;
   M r=s;
   for(M h=s;h;h&=h-1){
    int u=countr_zero(h);
    if(p.d[z][u]+pc(p.g[u]&s)<4){r=rem[z][s^(1u<<u)];break;}
   }
   rem[z][s]=r;
  }
 }
 vector<Need> needs{{0,N},{N,0}};
 for(int z:{0,1})for(M s=0;s<N;s++){
  M t=U-s;
  int i=pc(s)-p.a[z],j=pc(t)-p.a[1-z];
  int x=ex[z][s],y=ex[1-z][t];
  lo[z][s]=max(3+x-cap(i-1),5+y-cap(j+1));
  if(rem[z][s]&&((i<eps&&x>=-eps)||y>0||(j>=0&&y> -eps))){
   Need r{{N,N}};r.block[z]=rem[z][s];needs.push_back(r);
  }
 }
 for(M s=1;s<U;s++)if(ex[0][s]<=0&&ex[1][U-s]<=0&&rem[0][s]==s&&rem[1][U-s]==U-s)
   needs.push_back({s,U-s});
 for(M s=0;s<N;s++)edge[s]=pc(s)<2?-12:edge[s]-3*pc(s)+3-small(pc(s)+1);
 transform(edge,1);for(auto& r:lo)transform(r,-1);

 vector<Row> pool;
 for(int z:{0,1}){
  M allowed=0;for(int u=0;u<n;u++)if(p.d[z][u])allowed|=1u<<u;
  for(M q=N;q-->0;)if((q&allowed)==q&&edge[q]<=0){
   for(int h=max(3-p.f[z],lo[z][q]);h<=3;h++){
    int c=8-h-pc(q);
    if(c>=0&&c<=3+p.f[1-z])pool.push_back({z,h,q});
   }
  }
 }
 vector<Row> best,cur;
 unsigned cost=1000000;
 for(auto r:needs){
  cur.clear();bool longside=false;
  for(auto x:pool)if(r.block[x.z]!=N&&x.h+pc(x.q&r.block[x.z])<=3){
   cur.push_back(x);longside|=p.a[x.z]>=8;
  }
  if(cur.empty())return;
  unsigned a=cur.size()+(longside?50000:0);
  if(a<cost){best.swap(cur);cost=a;}
 }
 check(n<15&&!best.empty());forks.at(n)++;
 vector<Row> done;
 for(auto x:best){
  bool seen=false;
  for(auto y:done)if(x.h==y.h&&x.z==y.z&&pc(x.q)==pc(y.q)){
   M a=x.q&~y.q,b=y.q&~x.q;
   while(a){
    int i=countr_zero(a); M matched=0;
    for(M h=b;h;h&=h-1){
     int j=countr_zero(h);
     if(p.d[0][i]==p.d[0][j]&&p.d[1][i]==p.d[1][j]&&
        ((p.g[i]^p.g[j])&~((1u<<i)|(1u<<j)))==0){matched=1u<<j;break;}
    }
    if(!matched)break;
    a&=a-1;b^=matched;
   }
   if(!a){seen=true;break;}
  }
  if(seen)continue;
  done.push_back(x);
  Frame r=p;r.n++;r.a[x.z]++;r.f[x.z]-=3-x.h;
  r.g[n]=x.q;r.d[x.z][n]=x.h;r.d[1-x.z][n]=8-x.h-pc(x.q);
  for(int i=0;i<n;i++)if((x.q>>i)&1){r.g[i]+=N;r.d[x.z][i]--;}
  visit(r);
 }
}
int main(int argc,char**argv){
 if(argc!=2||(string(argv[1])!="0"&&string(argv[1])!="1"))return 2;
 eps=argv[1][0]-'0';Frame p;p.a[1]-=eps;p.f[0]=eps;
 visit(p);
 for(int k=3;k<=15;k++)cout<<k<<" "<<nodes[k]<<" "<<forks[k]<<"\n";
 cout<<"complete\n";
}
