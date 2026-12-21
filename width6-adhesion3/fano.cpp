#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;using U=uint64_t;using T=array<U,3>;using Key=vector<int>;
const array<array<int,3>,7> lines={{{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}}};
const U F=(1ull<<4)|(1ull<<8)|(1ull<<16)|(1ull<<32);const U keep=(1ull<<33)-1;
struct Mask {U q;int lo,hi;bool interval;};
struct Profile {T q;int row;array<int,3> perm;array<Mask,3> parts;};
array<array<int,7>,7> which,pairnum;
array<int,3> ii={0,0,1},jj={1,2,2};
Mask mm(U x){assert(x);int a=countr_zero(x),b=63-countl_zero(x);return {x,a,b, x==(((1ull<<(b-a+1))-1)<<a)};}
vector<Profile> readp(const char* fn,bool dom){
 ifstream f(fn);assert(f);map<T,pair<int,array<int,3>>> m;int i,n,d1,d2,d3,rows=0;
 while(f>>i>>n>>d1>>d2>>d3){T q;for(auto &v:q)f>>v;array<int,3>p={0,1,2};do{T r;for(int j=0;j<3;j++){int a=p[ii[j]],b=p[jj[j]];if(a>b)swap(a,b);r[j]=q[a+b-1];}m.try_emplace(r, i,p);}while(next_permutation(p.begin(),p.end()));++rows;}
 assert(rows==31);vector<Profile> v;for(auto [q,w]:m){bool keep=true;if(dom)for(auto [z,u]:m)if(z!=q&&((z[0]&q[0])==z[0])&&((z[1]&q[1])==z[1])&&((z[2]&q[2])==z[2])){keep=false;break;}if(keep)v.push_back({q,w.first,w.second,{mm(q[0]),mm(q[1]),mm(q[2])}});}
 cerr<<"rows="<<rows<<" labelled="<<m.size()<<" used="<<v.size()<<'\n';return v;
}
set<Key> cycles(int d){
 set<Key> out;array<int,7> order={0,1,2,3,4,5,6};
 do{for(int k=3;k<=7;k++){
  if(order[0]!=*min_element(order.begin(),order.begin()+k)||order[1]>order[k-1])continue;
  int used=0;Key z;for(int j=0;j<k;j++){int a=order[j],b=order[(j+1)%k], l=which[a][b];if(l>=d||(used>>l&1)){z.clear();break;}used|=1<<l;z.push_back(3*l+pairnum[a][b]);}
  if(!z.empty()){sort(z.begin(),z.end());out.insert(z);}
 }}while(next_permutation(order.begin(),order.end()));return out;
}
U sum(U a,U b){U r=0;while(b){int j=countr_zero(b);b&=b-1;r|=a<<j;}return r&keep;}
struct Case{
 vector<Profile> p; vector<Key> c; array<vector<int>,7> at;
 array<int,7> vals{},order{},pos{};array<Mask,21> cur;array<U,7> candidates{},prefixes{},rejects{};array<U,33> reason{};U winners=0,cycle_tests=0;int d;bool abort=false;U cap;
 Case(vector<Profile> p_,int d_,U cap_):p(p_),d(d_),cap(cap_){auto z=cycles(d);c.assign(z.begin(),z.end());iota(order.begin(),order.end(),0);
  // Choose order with more short completed constraints at each early prefix.
  array<int,7> best=order;array<int,6> score{};bool have=false;
  do{array<int,7> jj;for(int j=0;j<d;j++)jj[order[j]]=j;array<int,6>s{};
   for(auto& a:c){int x=0;for(int j:a)x=max(x,jj[j/3]);if(x>=2&&x<d-1)s[x-2]+=50-(int)a.size();}
   if(!have||s>score){have=true;score=s;best=order;}
  }while(next_permutation(order.begin(),order.begin()+d));order=best;
  for(int j=0;j<d;j++)pos[order[j]]=j;
  for(int j=0;j<(int)c.size();j++){int a=0;for(int f:c[j])a=max(a,pos[f/3]);at[a].push_back(j);}
  for(auto& row:at)sort(row.begin(),row.end(),[&](int a,int b){return c[a].size()<c[b].size();});
 }
 int test(const Key& a){int lo=0,hi=0;bool interv=true;for(int j:a){lo+=cur[j].lo;hi+=cur[j].hi;interv&=cur[j].interval;}
  U f=F;while(f){int x=countr_zero(f);if(lo<=x&&x<=hi){if(interv)return x;break;}f&=f-1;}if(!f)return 0;
  U q=1;for(int j:a){q=sum(q,cur[j].q);if(!q)return 0;}return (q&F)?countr_zero(q&F):0;
 }
 void rec(int h){if(h==d){if(++winners<=3){cerr<<"survivor";for(int i=0;i<d;i++)cerr<<' '<<vals[i];cerr<<'\n';}return;}
  int l=order[h];for(int i=0;i<(int)p.size()&&!abort;i++){
   if(cap&&accumulate(candidates.begin(),candidates.end(),U(0))>=cap){abort=true;return;}
   ++candidates[h];vals[l]=i;for(int j=0;j<3;j++)cur[3*l+j]=p[i].parts[j];int z=0;
   for(int i:at[h]){++cycle_tests;z=test(c[i]);if(z)break;}
   if(z){++reason[z];++rejects[h];}else{++prefixes[h];rec(h+1);}
  }
 }
 void report(){cout<<"lines "<<d<<" types "<<p.size()<<" circuits "<<c.size()<<" complete "<<!abort<<" surviving "<<winners<<" cycle_tests "<<cycle_tests<<'\n';cout<<"order";for(int i=0;i<d;i++)cout<<' '<<order[i];cout<<'\n';for(int i=0;i<d;i++)cout<<"depth "<<i+1<<" patterns "<<at[i].size()<<" trials "<<candidates[i]<<" rejects "<<rejects[i]<<" passes "<<prefixes[i]<<'\n';for(int i:{4,8,16,32})cout<<"C"<<i<<' '<<reason[i]<<'\n';}
};
int main(int ac,char**av){assert(ac==4||ac==5);for(int l=0;l<7;l++)for(int i=0;i<3;i++){int a=lines[l][ii[i]],b=lines[l][jj[i]];which[a][b]=which[b][a]=l;pairnum[a][b]=pairnum[b][a]=i;}
 auto p=readp(av[1],string(av[3])=="min");int d=stoi(av[2]);assert(d==6||d==7);Case c(p,d,ac==5?stoull(av[4]):0);c.rec(0);c.report();
}
