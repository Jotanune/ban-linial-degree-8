// Explorador a dos lados. No usar como certificado.
#include <bit>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstring>
using namespace std;
using msk=unsigned;
constexpr int MAX=17,N=1<<MAX;
inline int pc(msk a){return popcount(a);}
inline msk B(int i){return msk(1)<<i;}
#define EACH(i,S) for(msk a_##i=(S),i;a_##i&&((i=countr_zero(a_##i)),true);a_##i&=a_##i-1)
constexpr long long LIMIT=1000000;
int D[2],f[2],d[2][MAX],m=13,last=12,orig,root;
msk adj[MAX];
signed char E[N],wt[2][N],delta[2][N];
long long visited,stat[MAX+1],passed[MAX+1],nleaf;
bool print1=true,first=true;
void print(int k){
 cout<<"n "<<k<<" distances "<<D[0]<<" "<<D[1]<<" gaps "<<f[0]<<" "<<f[1]<<" |";
 for(int i=0;i<k;i++)cout<<" "<<adj[i]<<","<<d[0][i]<<","<<d[1][i];cout<<endl;
}
bool badcore(msk P){
 while(P){
  msk q=P;EACH(i,q)if(pc(adj[i]&P)<4)P^=B(i);
  if(q==P){int t=pc(P);if(t<=10)return true;
   int sum=0;EACH(i,P)sum+=pc(adj[i]&P);
   return sum>2*(5*t-(2*m+1)-7);
  }
 }
 return false;
}
struct Query{
 msk O,R,T; // on O: exactly neighbours R, or two of T if T is nonempty
 bool operator==(const Query&)const=default;
};
vector<Query> need[2][MAX+1];
int level;
void demand(int z,msk O,msk R=0,msk T=0){
 auto& l=need[z][level];Query t{O,R,T};
 if(!R&&!T){
   for(auto q:l)if(!q.R&&!q.T&&(O&~q.O)==0)return;
   for(int i=0;i<(int)l.size();)if(!l[i].R&&!l[i].T&&(l[i].O&~O)==0){l[i]=l.back();l.pop_back();}else i++;
 }else for(auto q:l)if(q==t)return;
 l.push_back(t);
}
struct Forced{int z,r;msk s,q,G[9],leaves;};vector<Forced> rules;
bool bare(msk s,int z){
 msk q=s;
 while(q){
   msk r=q;
   EACH(i,r)if(pc(q&adj[i])+d[z][i]<4)q^=B(i);
   if(q==r)break;
 }
 if(q)demand(z,q);
 return true;
}
bool links(msk s,int z,msk q,int r){
 // L_z + s maximal at m-r, opposite L_t + q contains known low levels
 int t=z^1;msk G[9]={},leaves=0;
 EACH(i,q){int h=d[t][i]+pc(adj[i]&q);if(h<5)return false;G[h]|=B(i);}
 EACH(i,s){int h=d[z][i]+pc(adj[i]&s);if(h<3)return false;if(h==3)leaves|=B(i);}
 if(!leaves)demand(z,s);
 if(r<=4){Forced info{z,r,s,q,{},leaves};copy(G,G+9,info.G);rules.push_back(info);}
 msk P=G[5];
 if(r>=2){
   EACH(i,P)if(adj[i]&P)return false;
   if(r==2){
    EACH(i,G[6]){
      msk W=adj[i]&P; int p=pc(W); if(p<2)continue;
      if(p>3)return false;
      EACH(x,leaves)if(pc(W&~adj[x])>1)return false;
      msk mates=G[6]&adj[i];
      EACH(j,W)mates&=adj[j];
      if(!mates){
        if(p>2)return false;
        demand(t,q,W|B(i));
      }
      if(p==3){
        if(pc(mates)>1)return false;
        EACH(x,leaves){
          if(pc((mates|B(i))&adj[x])!=1)return false;
          // P67
          EACH(a,G[6]&~adj[x])EACH(b,G[6]&adj[a]&~adj[x])
            if(pc(adj[a]&adj[b]&W)>=2)return false;
        }
      }

    }
    EACH(i,G[6])EACH(j,adj[i]&G[6])if(i<j&&pc(adj[i]&adj[j]&P)==1){
      demand(t,q,B(i)|B(j));
    }
    return true;
   }
   EACH(i,G[6])if(pc(adj[i]&P)>1)return false;
   EACH(i,G[7])if(pc(adj[i]&P)>2)return false;
   if(r>=4){
     if(pc(P)>r-1)return false;
     msk A=0;EACH(i,P)A|=adj[i]&G[6];
     EACH(i,A)if(adj[i]&A)return false;
   }
   return true;
 }
 // r = 1
 EACH(i,P){
   msk e=adj[i]&P;EACH(j,e){
    if(j<=i)continue;
    msk M=adj[j]&e;
    if(pc(M)>2)return false;
    if(!M)demand(t,q,B(i)|B(j));
    EACH(x,leaves)if(!(adj[x]&(B(i)|B(j))))return false;
    EACH(k,M){
     if(k<=j)continue; msk K=B(i)|B(j)|B(k);
     if(pc(leaves)>3)return false;
     msk seen=0;
     EACH(x,leaves){if(pc(adj[x]&K)!=2)return false;msk missed=K&~adj[x];if(missed&seen)return false;seen|=missed;}
     msk ears=(M|(adj[k]&(adj[i]|adj[j])))&P&~K;
     if(!ears)demand(t,q,0,K);
    }
   }
 }
 return true;
}

struct Extension{msk inside;int h;};
bool satisfies(Query t, Extension c){
 msk q=c.inside&t.O;
 if(!(t.R|t.T))return !q;
 if((t.R&~q)||(t.T&&pc(q&t.T)!=2))return false;
 return pc(q)==(t.T?2:pc(t.R))+3-c.h;
}
signed char bd[3][N];
void init_bd(msk P,int k){
 for(msk s=0;s<=P;s++){
  int n=pc(s);
  for(int z=0;z<2;z++){
   bd[z][s]=3+max(0,2*(n+1-D[z])-1)-delta[z][s];
  }
  bd[2][s]=n<3?10:3*n-4+max(0,2*(n+1-m)-1)-E[s];
 }
 for(int z=0;z<3;z++){
   auto v=bd[z];
   for(int i=1;i<=int(P);i*=2)for(int j=0;j<=int(P);j+=2*i)
    for(int h=j;h<j+i;h++) v[h]=min(v[h],v[h+i]);
 }
}
bool permit(int z,msk Q,int h,int g){
 for(msk q=Q;;q=(q-1)&Q){
  if(pc(q)>bd[2][q]||pc(q)+g>bd[z^1][q])return false;
  if(!q)break;
 }
 for(auto &rule:rules){
  int r=rule.r;
  msk q=rule.q,s=rule.s,p=rule.G[5],c=rule.G[6];
  if(z==rule.z){
    if(pc(s&Q)+h!=3)continue;
    if(r==1){
      EACH(i,p&~Q){
        if(p&adj[i]&~Q)return false;
      }
      EACH(i,p&Q)EACH(j,p&Q&adj[i]){
        if(j<=i)continue;
        if(adj[i]&adj[j]&p&~Q&rule.q)
            EACH(a,rule.leaves)if((adj[a]&B(i))&&(adj[a]&B(j)))return false;
      }
    }
    if(r==2){
      EACH(i,c)if(pc(adj[i]&p&~Q)>1)return false;
      EACH(i,c){
        msk a=p&adj[i];
        if(pc(a)!=3)continue;
        EACH(j,c&~Q)EACH(l,c&adj[j]&~Q)
            if(pc(a&adj[j]&adj[l])>=2)return false;
      }
      // P67 for degree 4 used separately
    }
  }else{
    int e=h+pc(Q&q);msk a=p&Q;
    if(e<5)return false;
    if(r>=2&&e==5&&a)return false;
    if(r>=3&&e==6&&pc(a)>1)return false;
    if(r>=3&&e==7&&pc(a)>2)return false;
    if(r==1&&e==5){
      EACH(i,a)EACH(y,rule.leaves)if(!(adj[i]&B(y))&&!(Q&B(y)))return false;
      EACH(i,a)EACH(j,a&adj[i]){
        if(pc(adj[i]&adj[j]&p)>=2)return false;
      }
    }
    if(r==2&&e==6){
      if(pc(a)>3)return false;
      EACH(x,rule.leaves)if(pc(a&~adj[x])>1)return false;
    }
  }
 }
 return true;
}
bool fit(int z,int k,const vector<Extension> &choices,const vector<Query>& tasks){
 if(f[z]||tasks.size()<2||tasks.size()>62)return true;
 using u64=unsigned long long;
 vector<u64> cover(choices.size());vector<vector<int>> idx(tasks.size());
 for(int i=0;i<int(choices.size());++i){
  for(int j=0;j<int(tasks.size());++j)if(satisfies(tasks[j],choices[i])){
    idx[j].push_back(i);cover[i]|=1ull<<j;
  }
 }
 int slots[MAX];copy(d[z],d[z]+k,slots);int budget=2;
 auto fill=[&](auto &&self,u64 todo,int n)->bool{
  if(!todo||--budget<0)return true;
  if(n>=m-D[z]-4)return true; // do not impose an extra numerical bound
  int j=countr_zero(todo);for(u64 a=todo;a;a&=a-1)if(idx[countr_zero(a)].size()<idx[j].size())j=countr_zero(a);
  for(int i:idx[j]){
    msk q=choices[i].inside;bool ok=true;EACH(v,q)if(!slots[v])ok=false;
    if(!ok)continue;
    EACH(v,q)--slots[v];
    if(self(self,todo&~cover[i],n+1))return true;
    EACH(v,q)++slots[v];
  }
  return false;
 };
 return fill(fill,(1ull<<tasks.size())-1,0);
}

int direction=0,alt=0;
long long rejected[10];
bool grow(int k){
 if(++visited>LIMIT)return true;
 stat[k]++;level=k;
 if(D[0]>=m-4||D[1]>=m-4)return true;
 const msk P=B(k)-1;
 for(int z=0;z<2;z++){
   need[z][k].clear();demand(z,0);wt[z][0]=f[z];delta[z][0]=-f[z];
 }
 for(int i=0;i<k;i++)assert(d[0][i]+d[1][i]+pc(adj[i])==8);
 for(msk s=1;s<=P;s++){
  int i=countr_zero(s),t=pc(s);
  msk q=s&(s-1);
  E[s]=E[q]+pc(adj[i]&q);
  if(t>=4&&E[s]>3*t-7+max(0,2*(t-m)-1)){rejected[1]++;return false;}
  for(int z=0;z<2;z++){
   wt[z][s]=wt[z][q]+3-d[z][i];delta[z][s]=E[s]-wt[z][s];
   if(delta[z][s]>max(0,2*(t-D[z])-1)){rejected[2]++;return false;}
  }
 }
 rules.clear();if(badcore(P)){rejected[3]++;return false;}
 for(int z=0;z<2;z++)for(msk s=0;s<=P;s++){
  int r=D[z]-pc(s);
  if(r>=1&&!delta[z][s]&&!links(s,z,P^s,r)){rejected[4]++;return false;}
  if((r>=0&&!delta[z][s])||delta[z^1][P^s]>0)bare(s,z);
 }
 init_bd(P,k);
 struct Task{int z;Query t;int n;};
 vector<Task> tasks;
 vector<Extension> choices[2];
 for(int z=0;z<2;z++){
   msk pool=0;for(int i=0;i<k;i++)if(d[z][i])pool|=B(i);
   for(msk q=pool;q;q=(q-1)&pool){
     int r=pc(q);if(r<2||r>5+f[z])continue;
     bool ok=true;
     EACH(i,q){
       msk e=q&adj[i];
       EACH(j,e)if(adj[j]&e){ok=false;break;}
       if(!ok)break;
     }
     if(!ok)continue;
     for(int h=3-f[z];h<=3;h++){
        if(8-r-h<0||8-r-h>3+f[z^1])continue;
        if(root==11&&D[z]==2){
          if(pc(q&3)!=1||pc(q&28)<2)continue;
        }
        if(permit(z,q,h,8-h-r))choices[z].push_back({q,h});
     }
   }
   if(false){rejected[6]++;return false;}
   for(auto t:need[z][k]){
     int n=0;
     for(auto c:choices[z])n+=satisfies(t,c);
     if(!n){rejected[5]++;return false;}
     tasks.push_back({z,t,n});
   }
 }
 passed[k]++;
 if(k>=last){
  if(print1){print(k);print1=false;}
  nleaf++;return first;
 }
 sort(tasks.begin(),tasks.end(),[](auto a,auto b){return a.n<b.n;});
 int tried=0;
 for(auto task:tasks){
   int z=task.z;bool success=false;
   for(auto opt:choices[z]){
    if(!satisfies(task.t,opt))continue;
    int h=opt.h;msk q=opt.inside;
    d[z][k]=h;d[z^1][k]=8-h-pc(q);
    D[z]++;f[z]+=h-3;adj[k]=q;
    EACH(i,q)adj[i]|=B(k),d[z][i]--;
    bool result=grow(k+1);
    EACH(i,q)adj[i]^=B(k),d[z][i]++;
    D[z]--;f[z]-=h-3;
    if(result){success=true; break;}
   }
   if(!success)return false;
   if(visited>LIMIT)return true;
   if(++tried>alt)break;
 }
 return true;
}
void edge(int i,int j){adj[i]|=B(j);adj[j]|=B(i);}
int main(int argc,char**argv){
 root=atoi(argv[1]);last=atoi(argv[2]);if(argc>=4)m=atoi(argv[3]);if(argc>=5)alt=atoi(argv[4]);
 if(root>=100){
  // two triples; centers 0,1 and 2,3; shared 4,5, remaining 6 and 7
  D[0]=2;D[1]=5;int cross=root-100;f[1]=1-cross;orig=8;
  edge(0,1);edge(2,3);if(cross)edge(0,2);
  for(int i=0;i<4;i++){edge(i,4);edge(i,5);edge(i,6+i/2);}
  for(int i=0;i<8;i++){d[0][i]=i<4?2:3;d[1][i]=8-pc(adj[i])-d[0][i];}
 }else{
  int a=root/10,b=root%10;
  D[0]=a+1;D[1]=b+1;orig=a+b+3;
  for(int i=0;i<orig;i++){
   adj[i]=i<2?(B(orig)-1)^B(i):3;
   d[0][i]=i<2?3-a:3;d[1][i]=i<2?3-b:3;
  }
 }
 bool ans=grow(orig);
 cout<<"outcome "<<ans<<" nodes "<<visited<<" leaves "<<nleaf<<endl;
 for(int i=orig;i<=last;i++)cout<<i<<" "<<stat[i]<<" "<<passed[i]<<"\n";
 for(auto x:rejected)cout<<x<<" ";cout<<endl;
}
