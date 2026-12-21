// Rooted breadth-first enumeration of bridgeless subcubic leaf blocks.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
static constexpr U bit(int v){return 1ULL<<v;}
static constexpr U low(int n){return bit(n)-1;}
struct Job{
 int n,split,mode=0,id=-1,cur=0;
 U a[64]{},f[64]{}; int deg[64]{};
 U nodes=0, leaves=0, solutions=0;
 ostream *out=&cout;
 void push(int u,int v){a[u]|=bit(v);a[v]|=bit(u);deg[u]++;deg[v]++;}
 void pop(int u,int v){a[u]^=bit(v);a[v]^=bit(u);deg[u]--;deg[v]--;}
 bool path(int x,int y,int l,U allow) const {
  if(l==1)return a[x]&bit(y);
  for(U q=a[x]&allow;q;q&=q-1){int z=countr_zero(q);if(path(z,y,l-1,allow^bit(z)))return true;}
  return false;
 }
 struct Left {
  int head[64],count=0,prev[128];U masks[128]{};
  Left(){fill(head,head+64,-1);}
  void add(int v,U mask){assert(count<128);masks[count]=mask;prev[count]=head[v];head[v]=count++;}
 };
 template<int k> void left_paths(int x,U used,Left& b) const {
  for(U q=a[x]&~used;q;q&=q-1){int y=countr_zero(q);if constexpr(k==1)b.add(y,used);else left_paths<k-1>(y,used|bit(y),b);}
 }
 template<int k> bool right_paths(int x,U used,U forbidden,const Left& b) const {
  for(U q=a[x]&~(used|forbidden);q;q&=q-1){int y=countr_zero(q);if constexpr(k==1){
    for(int t=b.head[y];t>=0;t=b.prev[t])if(!(b.masks[t]&used))return true;
   } else if(right_paths<k-1>(y,used|bit(y),forbidden,b))return true;}
  return false;
 }
 // Test whether a different rooted BFS expansion legally beats this partial word.
 bool smaller(int j,int sz,int cutoff,int *ord,int *at)const{
  if(j>cutoff||j>=sz)return false;
  int v=ord[j]; if(v>cutoff)return false;
  int x[2], k=0; U w=0;
  for(U q=a[v];q;q&=q-1){int t=countr_zero(q);if(at[t]<0){assert(k<2);x[k++]=t;}else if(at[t]>j)w|=bit(at[t]);}
  w|=low(k)<<sz;
  if(w!=f[j])return w<f[j];
  if(j==cutoff)return false;
  if(!k)return smaller(j+1,sz,cutoff,ord,at);
  for(int r=0;r<k;r++){
   if(r==1 && x[0]>cutoff && x[1]>cutoff && a[x[0]]==a[x[1]])break;
   for(int i=0;i<k;i++){ord[sz+i]=x[(i+r)%k];at[ord[sz+i]]=sz+i;}
   bool ans=smaller(j+1,sz+k,cutoff,ord,at);
   for(int i=0;i<k;i++)at[x[i]]=-1;
   if(ans)return true;
  }
  return false;
 }
 void advance(int u,int next,int cut,int open,int p){
  int rem=n-next;
  if(u+1<n){
   if(cut<2 || next<=u+1)return;
   if(rem && open < (rem==1?3:rem==2?4:rem%2?3:2))return;
   if(rem==1){int avail=0;for(int i=u+1;i<next;i++)avail+=(deg[i]<3);if(avail<3)return;}
  }else if(cut || open || rem)return;
  int order[64],pos[64]; fill(pos,pos+64,-1);order[0]=pos[0]=0;
  f[u]=a[u]&~low(u+1);
  if(!smaller(0,1,u,order,pos)) walk(u+1,next,cut,open,p);
 }
 int bridgeDfs(int v,int par,int &time,int *seen,bool& bridge)const {
  int lowv=seen[v]=++time;
  for(U q=a[v];q;q&=q-1){int w=countr_zero(q);if(w==par)continue;if(seen[w]){lowv=min(lowv,seen[w]);continue;}
   int t=bridgeDfs(w,v,time,seen,bridge);if(t>seen[v])bridge=true;lowv=min(lowv,t);
  }
  return lowv;
 }
 void walk(int u,int next,int cut,int open,int p){
  if(u==n){
   leaves++;int time=0,seen[64]{};bool br=false;bridgeDfs(0,-1,time,seen,br);
   if(!br && time==n){solutions++;cout<<"solution "<<n<<"\n";for(int i=0;i<n;i++)for(U q=a[i]&~low(i+1);q;q&=q-1)cout<<i<<' '<<countr_zero(q)<<'\n';cout.flush();}
   return;
  }
  if(u==split && mode==1){
   *out<<cur++<<' '<<u<<' '<<next<<' '<<cut<<' '<<open<<' '<<p;
   for(int i=0;i<u;i++)*out<<' '<<f[i];*out<<'\n';return;
  }
  nodes++;
  int d=deg[u], r=3-d; assert(d>0 && r>=0);
  int nc=cut+3-2*d;
  if(r==0){advance(u,next,nc,open,p);return;}
  int cand[64],cn=0;
  Left base;bool made=false;
  auto bad=[&](int v,int p,Left& b,bool &ready){
   U allow=~(bit(u)|bit(v));
   if(path(u,v,3,allow) || (p>=7 && path(u,v,7,allow)))return true;
   if(p<15)return false;
   if(!ready){left_paths<7>(u,bit(u),b);ready=true;}
   return b.count && right_paths<8>(v,bit(v),bit(u),b);
  };
  for(int v=u+1;v<next;v++)if(deg[v]<3 && !bad(v,p,base,made))cand[cn++]=v;
  for(int i=0;i<cn;i++){
   int v=cand[i];push(u,v);
   if(r==1)advance(u,next,nc,open-2,p+1);
   else {
    Left second;bool made2=false;
    for(int j=i+1;j<cn;j++) {int w=cand[j];if(!bad(w,p+1,second,made2)){push(u,w);advance(u,next,nc,open-4,p+2);pop(u,w);}}
    if(next<n){push(u,next);advance(u,next+1,nc,open-1,p+2);pop(u,next);}
   }
   pop(u,v);
  }
  if(next+r<=n){
   for(int j=0;j<r;j++)push(u,next+j);
   advance(u,next+r,nc,open+r,p+r);
   for(int j=0;j<r;j++)pop(u,next+j);
  }
 }
};
int main(int argc,char**argv){
 if(argc<4)return 2;
 int n=stoi(argv[2]), split=stoi(argv[3]);string mode=argv[1];
 if(n<5 || n>61 || n%2==0 || split<1 || split>=n)return 2;
 if(mode=="split"||mode=="full"){
  Job j;j.n=n;j.split=split;j.mode=mode=="split";j.push(0,1);j.push(0,2);j.f[0]=6;
  j.walk(1,3,2,4,2);
  cerr<<"spine n="<<n<<" nodes="<<j.nodes<<" shards="<<j.cur<<" leaves="<<j.leaves<<" solutions="<<j.solutions<<endl;
  return 0;
 }
 if(mode=="subsplit"&&argc==8){
  ifstream in(argv[4]); if(!in)return 3;
  int target=stoi(argv[5]), depth=stoi(argv[7]);
  if(depth<=split||depth>=n)return 2;
  int id,u,next,cut,open,p;
  while(in>>id>>u>>next>>cut>>open>>p){
   if(u!=split)return 4;
   Job j;j.n=n;j.split=depth;j.mode=1;
   for(int i=0;i<u;i++){if(!(in>>j.f[i]))return 4;for(U q=j.f[i];q;q&=q-1)j.push(i,countr_zero(q));}
   if(id!=target)continue;
   j.walk(u,next,cut,open,p);
   cerr<<"subsplit parent="<<id<<" depth="<<depth<<" shards="<<j.cur<<" spine_nodes="<<j.nodes<<endl;
   return 0;
  }
  return 4;
 }
 if(mode!="run"||argc!=7)return 2;
 ifstream in(argv[4]);if(!in)return 3;
 int l=stoi(argv[5]),h=stoi(argv[6]);U total=0,leaves=0,solutions=0;int count=0;
 int id,u,next,cut,open,p;
 while(in>>id>>u>>next>>cut>>open>>p){
  Job j;j.n=n;j.split=split;
  for(int i=0;i<u;i++){in>>j.f[i];for(U q=j.f[i];q;q&=q-1)j.push(i,countr_zero(q));}
  if(id<l)continue;
  if(id>=h)break;
  j.walk(u,next,cut,open,p);count++;total+=j.nodes;leaves+=j.leaves;solutions+=j.solutions;
  cout<<"shard "<<n<<' '<<id<<" nodes "<<j.nodes<<" leaves "<<j.leaves<<" solutions "<<j.solutions<<endl;
 }
 cerr<<"complete n="<<n<<" requested=["<<l<<','<<h<<") shards="<<count<<" nodes="<<total<<" leaves="<<leaves<<" solutions="<<solutions<<endl;
}
