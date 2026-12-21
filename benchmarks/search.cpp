#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t; using C=array<int,3>; using E=pair<int,int>;
struct G {
 int n; int a[128][3]{}; int d[128]{}; U bit[128];
 G(int n):n(n){for(int i=0;i<n;i++)bit[i]=U(1)<<i;}
 void add1(int u,int v){assert(d[u]<3 && !has(u,v) && u!=v); a[u][d[u]++]=v;}
 void add(E e){auto [u,v]=e;add1(u,v);add1(v,u);}
 void del1(int u,int v){int i=0;while(i<d[u]&&a[u][i]!=v)i++;assert(i<d[u]);a[u][i]=a[u][--d[u]];}
 void del(E e){auto [u,v]=e;del1(u,v);del1(v,u);}
 bool has(int u,int v) const {for(int j=0;j<d[u];j++)if(a[u][j]==v)return true;return false;}
 vector<E> edges() const {vector<E> es;for(int u=0;u<n;u++)for(int i=0;i<d[u];i++)if(u<a[u][i])es.emplace_back(u,a[u][i]); sort(es.begin(),es.end());return es;}
 bool conn() const {U seen=1;int q[128]={0}, b=0,t=1;while(b<t){int u=q[b++];for(int i=0;i<d[u];i++){int v=a[u][i];if(!(seen&bit[v])){seen|=bit[v];q[t++]=v;}}}return t==n;}
};
struct Count {
 struct H{U mask; int next;};
 H p[3][130]; int head[3][128], used[3]; G* g; C c;
 template<bool front> void path(int u,int l,U seen){
  int k=-1;
  if constexpr(front){if(l==1)k=0;else if(l==3)k=1;else if(l==7)k=2;}
  else {if(l==2)k=0;else if(l==4)k=1;else if(l==8)k=2;}
  if(k>=0){
   U cut=seen^g->bit[u];
   if constexpr(front){int i=used[k]++;assert(i<130);p[k][i]={cut,head[k][u]};head[k][u]=i;}
   else for(int i=head[k][u];i>=0;i=p[k][i].next)c[k]+= !(p[k][i].mask&cut);
  }
  if(l==(front?7:8))return;
  for(int i=0;i<g->d[u];i++){int v=g->a[u][i];U b=g->bit[v];if(!(seen&b))path<front>(v,l+1,seen|b);}
 }
 C operator()(G& graph,E e){g=&graph;auto [a,b]=e;assert(!g->has(a,b));memset(head,-1,sizeof head);memset(used,0,sizeof used);c={};path<true>(a,0,g->bit[a]);path<false>(b,0,g->bit[b]);return c;}
};
bool find_path(const G& g, int r, int v, int len, U seen, vector<int>& p){
 if(!len)return g.has(v,r);
 for(int i=0;i<g.d[v];i++){int w=g.a[v][i]; if(w>r && !(seen&g.bit[w])){p.push_back(w);if(find_path(g,r,w,len-1,seen|g.bit[w],p))return true;p.pop_back();}}
 return false;
}
vector<E> defect(const G& g,C c){
 int k=c[0]?0:c[1]?1:2;if(!c[k])return {};int L=4<<k;
 for(int r=0;r<g.n;r++) { vector<int> p={r}; if(find_path(g,r,r,L-1,g.bit[r],p)){vector<E> a;for(int i=0;i<L;i++)a.emplace_back(minmax(p[i],p[(i+1)%L]));return a;} }
 throw logic_error("cycle missing");
}
C& operator+=(C& a,const C& b){for(int k=0;k<3;k++)a[k]+=b[k];return a;}
C& operator-=(C& a,const C& b){for(int k=0;k<3;k++)a[k]-=b[k];return a;}
int total(C c){return c[0]+c[1]+c[2];}
C full(G g){Count f;C c={};for(auto e:g.edges()){g.del(e);c+=f(g,e);}return c;}
G load(string s){ifstream f(s);int n; if(!(f>>n)||n<4||n>126)throw runtime_error("bad file/order: "+s);G g(n);int a,b; while(f>>a>>b){if(a<0||a>=n||b<0||b>=n)throw runtime_error("invalid vertex");g.add({a,b});}for(int i=0;i<n;i++)assert(g.d[i]==3);assert(g.conn());return g;}
G prism(int n){G g(n);int h=n/2; for(int i=0;i<h;i++){g.add({i,(i+1)%h});g.add({i+h,(i+1)%h+h});g.add({i,i+h});}return g;}
G expand(G g,int u){G h(g.n+2);auto es=g.edges();for(auto e:es)if(e.first!=u&&e.second!=u)h.add(e);int v=g.n,w=v+1;h.add({u,v});h.add({v,w});h.add({w,u});h.add({u,g.a[u][0]});h.add({v,g.a[u][1]});h.add({w,g.a[u][2]});return h;}
void dump(const string& p,const G& g){string t=p+".tmp";ofstream f(t);f<<g.n<<'\n';for(auto [u,v]:g.edges())f<<u<<' '<<v<<'\n';f.close();filesystem::rename(t,p);}
int main(int argc,char**argv){
 if(argc>1&&string(argv[1])=="count"){auto g=load(argv[2]);C c=full(g);cout<<g.n<<" "<<c[0]<<' '<<c[1]<<' '<<c[2]<<"\n";return 0;}
 int n=stoi(argv[1]);uint64_t seed=stoull(argv[2]);int steps=stoi(argv[3]);string out=argv[4];int mode=stoi(argv[5]);mt19937_64 rng(seed);
 G g=n==4?G(4):prism(n);if(n==4) for(int u=0;u<4;u++)for(int v=u+1;v<4;v++)g.add({u,v});
 if(argc>6){g=load(argv[6]);while(g.n<n){
   if(mode!=6)g=expand(g,rng()%g.n);
   else {auto es=g.n;vector<pair<int,int>> vv;for(int u=0;u<es;u++){auto t=expand(g,u);auto c=full(t);if(c[0]==0&&c[1]==0)vv.emplace_back(c[2],u);}sort(vv.begin(),vv.end());if(vv.empty()){cerr<<"none of the triangle contractions is feasible\n";return 3;}auto u=vv[rng()%min(5,(int)vv.size())].second;g=expand(g,u);}
  }assert(g.n==n);}
 Count f;vector<E> es=g.edges();C c=full(g), cb=c;G best=g;int improvements=0, valid=0,accepted=0;
 auto print=[&](int it,bool end){cout<<(end?"END":"BEST")<<' '<<n<<' '<<seed<<' '<<it<<' '<<cb[0]<<' '<<cb[1]<<' '<<cb[2]<<' '<<valid<<' '<<accepted<<" mode="<<mode<<'\n'<<flush;};
 if(mode==6)assert(!c[0]&&!c[1]);
 print(0,false);dump(out,g); const int block=4000; 
 auto score=[&](C a){return (mode==1||mode==7)? 180*a[0]+75*a[1]+a[2]:mode==2?24*a[0]+10*a[1]+a[2]:mode==3?3*a[0]+2*a[1]+a[2]:mode==4?a[0]+3*a[1]+a[2]:mode==5?2*a[0]+2*a[1]+a[2]:total(a);};
 int weighted=score(c);G weighted_g=g;C weighted_c=c; vector<int> bad; bool stale=true;
 for(int t=1;t<=steps&&total(cb);t++){
  if(t%block==0){if(mode){g=weighted_g;c=weighted_c;}else{g=best;c=cb;}es=g.edges();stale=true;}
  if(stale && total(c)<=12){bad.clear();for(auto e:defect(g,c))for(int i=0;i<(int)es.size();i++)if(minmax(es[i].first,es[i].second)==minmax(e.first,e.second))bad.push_back(i);stale=false;}
  int ids[3]={int(rng()%es.size()),int(rng()%es.size()),int(rng()%es.size())};
  if(!stale&&!bad.empty()&&rng()%4!=0)ids[0]=bad[rng()%bad.size()];
  int m=(rng()%5==0)?3:2; E old[3],nu[3]; U vv=0;
  if(m==2){for(int e=0;e<2;e++)old[e]=es[ids[e]];}
  else for(int e=0;e<3;e++)old[e]=es[ids[e]];
  for(int e=0;e<m;e++)vv|=g.bit[old[e].first]|g.bit[old[e].second];
  if(__builtin_popcountll((uint64_t)vv)+__builtin_popcountll((uint64_t)(vv>>64))!=2*m)continue;
  E h[3]; for(int e=0;e<m;e++){h[e]=old[e];if(rng()&1)swap(h[e].first,h[e].second);}
  bool legal=true;for(int e=0;e<m;e++){nu[e]={h[e].first,h[(e+1)%m].second};if(g.has(nu[e].first,nu[e].second))legal=false;}
  if(!legal)continue;
  ++valid; C delta={};for(int e=0;e<m;e++){g.del(old[e]);delta-=f(g,old[e]);}for(int e=0;e<m;e++){delta+=f(g,nu[e]);g.add(nu[e]);}
  C nc=c; nc+=delta;
  double phase=double(t%block)/block;double start=mode==1?9:mode==2?6:mode==7&&(cb[0]||cb[1])?30+7*((t/block)%4):mode>=6?4.5+2.5*((t/block)%4):mode>=3?1.5+0.5*((t/block)%4):1.5+0.7*((t/block)%4); if(t<=block&&argc<7)start*=3.5;
  double temp=start*exp(-4.6*phase);int vol=score(delta);
  if(((mode<6||(mode==7&&(cb[0]||cb[1])))||(nc[0]==0&&nc[1]==0))&&(vol<=0||generate_canonical<double,53>(rng)<exp(-vol/temp))&&g.conn()){
   ++accepted;c=nc;for(int e=0;e<m;e++)es[ids[e]]=nu[e];stale=true;
   if(accepted<=60 || accepted%350==0)assert(c==full(g));
   if(score(c)<weighted){weighted=score(c);weighted_g=g;weighted_c=c;}
   if(mode==7?(make_pair(bool(c[0]||c[1]),score(c))<make_pair(bool(cb[0]||cb[1]),score(cb))):(total(c)<total(cb)||(total(c)==total(cb)&&c<cb))){++improvements;cb=c;best=g;assert(cb==full(g));if(improvements%8==0||total(cb)<20){print(t,false);dump(out,g);}}
  }else{for(int e=0;e<m;e++)g.del(nu[e]);for(int e=0;e<m;e++)g.add(old[e]);}
 }
 assert(cb==full(best));dump(out,best);print(steps,true); return 0;
}
