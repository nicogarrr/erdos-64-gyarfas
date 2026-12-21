#define main exact_cli_main
#include "exact.cpp"
#undef main
#include <random>
static mt19937_64 r(640045);
int main(){
 U yes=0,no=0,posfrontier=0,bridgeless=0,twocut=0,type1=0,type2=0;
 for(int t=0;t<26000;t++){
  int n=17+2*(t%16), port=n-1;Job g;g.n=n;
  // Generate a connected random simple near-cubic graph by rejection of the pairing model.
  vector<int> sockets;
  for(int i=0;i<n;i++)for(int j=0;j<(i==port?2:3);j++)sockets.push_back(i);
  for(;;){
   shuffle(sockets.begin(),sockets.end(),r);g=Job{};g.n=n;
   size_t k=0;
   for(;k<sockets.size();k+=2){int x=sockets[k],y=sockets[k+1];if(x==y||(g.a[x]&bit(y)))break;g.push(x,y);}
   if(k!=sockets.size())continue;
   int seen[64]{}, tm=0; bool br=false;g.bridgeDfs(port,-1,tm,seen,br);if(tm==n)break;
  }
  if(t<3000){
   int seen[64]{},tm=0;bool br=false;g.bridgeDfs(port,-1,tm,seen,br);if(!br){
    bridgeless++;
    vector<int> order{port};U found=bit(port);
    for(int j=0;j<n;j++){
     vector<int> fresh;
     for(U q=g.a[order[j]]&~found;q;q&=q-1){int v=countr_zero(q);fresh.push_back(v);found|=bit(v);}
     shuffle(fresh.begin(),fresh.end(),r);for(int v:fresh)order.push_back(v);
    }
    if(g.a[order[1]]&bit(order[2]))type2++;else type1++;
    int pos[64];for(int j=0;j<n;j++)pos[order[j]]=j;
    Job a;a.n=n;a.push(0,1);a.push(0,2);int cut=2,open=4,next=3;
    for(int u=1;u<n;u++){
     int d=a.deg[u],r=3-d, nold=0, nnew=0, onext=next;
     vector<int> later;
     for(U q=g.a[order[u]];q;q&=q-1){int v=pos[countr_zero(q)];if(v>u)later.push_back(v);}
     sort(later.begin(),later.end());
     for(int v:later){if(v>=onext){assert(v==next);next++;nnew++;}else nold++;a.push(u,v);}
     assert((int)later.size()==r);
     cut+=3-2*d;open+=-r-nold+2*nnew;
     int direct=0,dcut=0;
     for(int i=u+1;i<next;i++)direct+=3-a.deg[i];
     for(int i=0;i<=u;i++)dcut+=popcount(a.a[i]&~low(u+1));
     assert(open==direct&&cut==dcut);
     if(u+1<n){assert(cut>=2 && next>u+1);twocut+=cut==2;int rem=n-next;
      assert(!rem || open >= (rem==1?3:rem==2?4:rem%2?3:2));
      if(rem==1){int available=0;for(int i=u+1;i<next;i++)available+=a.deg[i]<3;assert(available>=3);}
     }else assert(cut==0&&open==0&&next==n);
     posfrontier++;
    }
   }
  }
  vector<pair<int,int>> edges;
  for(int i=0;i<n;i++)for(U q=g.a[i]&~low(i+1);q;q&=q-1)edges.emplace_back(i,countr_zero(q));
  shuffle(edges.begin(),edges.end(),r);auto [x,y]=edges[0];
  for(int k=0;k<1+(t%9);k++){auto [u,v]=edges[k];g.pop(u,v);}
  Job::Left left;g.left_paths<7>(x,bit(x),left);
  bool direct=g.path(x,y,15,~(bit(x)|bit(y))), mid=left.count&&g.right_paths<8>(y,bit(y),bit(x),left);
  assert(direct==mid);
  if(mid)yes++;else no++;
 }
 assert(yes&&no&&twocut&&type1&&type2);
 cout<<"C16 edge-closure check: "<<yes<<" positive, "<<no<<" negative, zero direct/MITM mismatches\n";
 cout<<"Root-BFS frontier invariants: "<<posfrontier<<" prefixes in "<<bridgeless<<" random bridgeless completions; "<<twocut<<" size-two cuts; root types "<<type1<<"/"<<type2<<"; zero mismatches\n";
}
