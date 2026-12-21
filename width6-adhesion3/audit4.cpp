// Independent audit: four pieces are the vertices of K4, and the six
// intersection contacts are its edges. A mixed cycle follows a cycle of K4.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using Q=std::array<unsigned,3>;
const std::vector<std::vector<int>> circuits={{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3},{0,1,3,2},{0,2,1,3}};
int field(int at,int i,int j){assert(at!=i&&at!=j&&i!=j);return i+j-(i>at)-(j>at)-1;}
std::vector<int> decode(unsigned x){std::vector<int> q;for(int i=2;i<32;++i)if((x>>i)&1)q.push_back(i);return q;}
int main(int argc,char**argv){
 assert(argc==2);std::ifstream in(argv[1]);assert(in);std::map<Q,std::array<int,4>> sig;
 int id,n,d1,d2,d3;Q r;int rows=0;
 while(in>>id>>n>>d1>>d2>>d3>>r[0]>>r[1]>>r[2]){
  assert(n>=1&&n<=15&&d1>=1&&d2>=1&&d3>=1);std::array<int,3> m={0,1,2};
  do{Q q={r[m[0]+m[1]-1],r[m[0]+m[2]-1],r[m[1]+m[2]-1]};sig.try_emplace(q,std::array<int,4>{id,m[0],m[1],m[2]});}while(std::next_permutation(m.begin(),m.end()));++rows;
 }
 assert(rows==31&&sig.size()==76);
 std::vector<std::array<int,3>> profiles;std::map<unsigned,int> index;std::vector<std::vector<int>> types;
 for(auto&[q,x]:sig){std::array<int,3> s;for(int j=0;j<3;++j){auto i=index.try_emplace(q[j],types.size());if(i.second)types.push_back(decode(q[j]));s[j]=i.first->second;}profiles.push_back(s);}
 const int N=profiles.size(),K=types.size();std::vector<unsigned> table3(K*K*K),table4(K*K*K*K);
 for(int a=0;a<K;++a)for(int b=0;b<K;++b)for(int c=0;c<K;++c){
  unsigned sums=0;for(int x:types[a])for(int y:types[b])for(int z:types[c])if(x+y+z<=32)sums|=unsigned(x+y+z==8?1:x+y+z==16?2:x+y+z==32?4:0);
  table3[(a*K+b)*K+c]=sums;
  for(int d=0;d<K;++d){
   unsigned sums4=0;std::array<bool,33> S{};
   for(int x:types[a])for(int y:types[b])for(int z:types[c])if(x+y+z<31)S[x+y+z]=true;
   for(int w:types[d]){if(w<=8&&S[8-w])sums4|=1;if(w<=16&&S[16-w])sums4|=2;if(w<=32&&S[32-w])sums4|=4;}
   table4[((a*K+b)*K+c)*K+d]=sums4;
  }
 }
 std::array<int,4> ids{};
 auto value=[&](const std::vector<int>& c){int k=0,size=c.size();for(int u=0;u<size;++u){int i=c[u],j=c[(u+1)%size],z=c[(u+size-1)%size];k=k*K+profiles[ids[i]][field(i,j,z)];}return size==3?table3[k]:table4[k];};
 std::uint64_t prefixes=0,survive=0;std::array<std::uint64_t,3> all_reject{};std::array<std::uint64_t,8> layer{};
 for(ids[0]=0;ids[0]<N;ids[0]++)for(ids[1]=0;ids[1]<N;ids[1]++)for(ids[2]=0;ids[2]<N;ids[2]++){
  if(!value(circuits[0]))++prefixes;
  for(ids[3]=0;ids[3]<N;ids[3]++){
   unsigned m=0;for(auto&c:circuits)m|=value(c);++layer[m];if(!m)++survive;for(int j=0;j<3;j++)if(m>>j&1)++all_reject[j];
  }
 }
 std::cout<<"four_lines_all_labelled "<<N<<" mask_types "<<K<<" triangle_prefixes "<<prefixes<<" full_assignments "<<std::accumulate(layer.begin(),layer.end(),std::uint64_t(0))<<" surviving "<<survive<<'\n';
 for(int i=0;i<8;++i)std::cout<<"detected_set_mask "<<i<<" assignments "<<layer[i]<<'\n';
 assert(!survive);
}
