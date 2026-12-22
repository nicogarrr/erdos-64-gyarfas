// Exact coverage design: longest rim, demanded ears, then all allowed chords.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;const int N=34;constexpr U B(int v){return 1ull<<v;}int pc(U s){return __builtin_popcountll(s);}int lo(U s){return __builtin_ctzll(s);}
struct Limit{};
struct Solver{
 array<U,N>a{};U ports=0;int c,n;bool minimal; int root_v=0,root_d=0; struct Hist{int u,v,d;U old,inc;}; vector<Hist> history; uint64_t historical_reject=0,root_reject=0; uint64_t nodes=0,steps=0,cands=0,reject=0,leaves=0,attempted=0;uint64_t nmax,smax; chrono::steady_clock::time_point stop;
 vector<int> prefix,route_moves; bool frontier=false,reached=false;
 array<U,N> forbidden_path{},forbidden_ear{};
 Solver(int C,bool M,uint64_t nc,uint64_t sc,int time):c(C),n(C),minimal(M),nmax(nc),smax(sc),stop(chrono::steady_clock::now()+chrono::seconds(time)){
  for(int i=0;i<c;i++)join(i,(i+1)%c);
  for(int d=1;d<N;d++)for(int l=1;l<N;l++)if(l+d>c||l+d==4||l+d==8||l+d==16||l+d==32){forbidden_path[d]|=B(l);forbidden_ear[l]|=B(d);}
 }
 void join(int i,int j){a[i]|=B(j);a[j]|=B(i);} void cut(int i,int j){a[i]^=B(j);a[j]^=B(i);} 
 int deg(int v){return pc(a[v]);} U goal(){return (B(n)-1);}
 void work(){if(chrono::steady_clock::now()>stop||++nodes>nmax)throw Limit{};}
 void tick(){if(++steps>smax||((steps&8191)==0&&chrono::steady_clock::now()>stop))throw Limit{};}
 bool bad_end(int u){if(ports&B(u))return true;if(deg(u)<3)return false;return (a[u]&ports)!=0;}
 bool pathbad(int v,int t,int d,int l,U seen){
  tick();if(v==t){int k=l+d;return k>c||k==4||k==8||k==16||k==32;}
  if(l+n-pc(seen)+d<=c){bool needed=false;for(int k:{4,8,16,32})if(l+d<k&&k<=l+n-pc(seen)+d)needed=true;if(!needed)return false;}
  for(U r=a[v]&~seen;r;r&=r-1){int w=lo(r);if(pathbad(w,t,d,l+1,seen|B(w)))return true;}return false;
 }
 bool profile_enabled=getenv("POLE_PROFILE")!=nullptr;
 bool early_enabled=profile_enabled&&getenv("POLE_PROFILE_EARLY")!=nullptr;
 void profile(int v,int l,U seen,array<U,N>& masks){
  tick();masks[v]|=B(l);for(U f=a[v]&~seen;f;f&=f-1){int w=lo(f);profile(w,l+1,seen|B(w),masks);}
 }
 void early_profile(int v,int l,U seen,array<U,N>&masks,array<U,N>&pending,int& left){
  tick();
  U found=pending[v]&forbidden_ear[l];
  if(found){pending[v]^=found;left-=pc(found);masks[v]|=B(l);}
  for(U f=a[v]&~seen;f&&left;f&=f-1){int w=lo(f);early_profile(w,l+1,seen|B(w),masks,pending,left);}
 }
 bool available(int u,int v,int d){
  if(u==v||bad_end(u)||bad_end(v)||(d==1&&(a[u]&B(v))))return false;
  if(minimal){bool x=deg(u)>=3,y=deg(v)>=3;if(d==1&&x&&y)return false;for(int w:{u,v})if(deg(w)>=3)for(U r=a[w];r;r&=r-1)if(deg(lo(r))>=4)return false;}
  return true;
 }
 bool earok(int u,int v,int d,const array<U,N>*masks=nullptr){++attempted;if(!available(u,v,d))return false;
  const bool bad=masks?bool((*masks)[v]&forbidden_path[d]):pathbad(u,v,d,0,B(u));
  if(bad){++reject;return false;}return true;
 }
 bool canonical_root(){
  const U rim=B(c)-1;
  auto sep=[&](int i,int j){int d=abs(i-j);return min(d,c-d);};
  for(int i=0;i<c;i++)for(U f=a[i]&rim&~(B(i+1)-1);f;f&=f-1){int j=lo(f),s=sep(i,j);if(s>1&&(root_d==2||s<root_v)){++root_reject;return false;}}
  if(root_d==2)for(int i=c;i<n;i++)for(U f=a[i]&rim;f;f&=f-1)for(U g=f&(f-1);g;g&=g-1)if(sep(lo(f),lo(g))<root_v){++root_reject;return false;}
  return true;
 }
 bool histories(){
  for(const auto&h:history){
   U next=a[h.u]&~h.inc&~B(h.u),seen=B(h.u);
   for(int len=1;len<=h.d&&next;len++){
    U ends=next&h.old;
    if(ends&&(len<h.d||lo(ends)<h.v)){++historical_reject;return false;}
    if(len==h.d)break;
    seen|=next; U fresh=next&~h.old; next=0;
    for(;fresh;fresh&=fresh-1)next|=a[lo(fresh)];
    next&=~seen;
   }
  }
  return true;
 }
 void ear(int u,int v,int d,bool root=false,const array<U,N>*masks=nullptr){if(!earok(u,v,d,masks))return;int old=n,prev=u;Hist rec{u,v,d,goal(),a[u]};for(int k=1;k<d;k++){join(prev,n);prev=n++;}join(prev,v);
  if(!root)history.push_back(rec);
  if(canonical_root()&&histories()){
   if(root)search();else descend(1+d*N+v);
  }
  if(!root)history.pop_back();
  cut(prev,v);while(n>old){int w=--n;cut(w==old?u:w-1,w);}}
 void paths(int v,int t,U seen,U&mask,array<vector<int>,N>&wit,vector<int>&r){tick();if(v==t){int l=pc(seen)-1;if(!(mask&B(l)))wit[l]=r;mask|=B(l);return;}
  for(U xs=a[v]&~seen;xs;xs&=xs-1){int w=lo(xs);r.push_back(w);paths(w,t,seen|B(w),mask,wit,r);r.pop_back();}}
 U component(int v,int banned,int ci=-1,int cj=-1,int di=-1,int dj=-1){U done=0,f=B(v);while(f){int x=lo(f);f^=B(x);done|=B(x);U s=a[x];if(banned>=0)s&=~B(banned);for(auto [i,j]:{pair{ci,cj},pair{di,dj}}){if(i<0)continue;if(x==i)s&=~B(j);if(x==j)s&=~B(i);}f|=s&~done;}return done;}
 void output(){
  int p=lo(ports),q=lo(ports^B(p));if(a[p]&B(q))throw logic_error("adjacent ports");
  for(int i=0;i<N;i++)if(deg(i)<((ports&B(i))?2:3)||((ports&B(i))&&deg(i)!=2))throw logic_error("degree gate");
  for(U x=a[p]|a[q];x;x&=x-1)if(deg(lo(x))!=3)throw logic_error("port neighbor gate");
  for(int i=0;i<N;i++)if(pc(component(i==0?1:0,i))!=N-1)throw logic_error("biconnectivity / D33 gate contradicts a complete leaf");
  join(p,q);vector<pair<int,int>> es;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(a[i]&B(j))es.emplace_back(i,j);
  for(unsigned i=0;i<es.size();i++)for(unsigned j=i+1;j<es.size();j++)if(pc(component(0,-1,es[i].first,es[i].second,es[j].first,es[j].second))!=N)throw logic_error("3-edge cap gate contradicts a complete leaf");
  cut(p,q);
  U m=0;array<vector<int>,N>wit;vector<int>route{p};paths(p,q,B(p),m,wit,route);
  if(!(m&(B(3)|B(7)|B(15)|B(31))))throw logic_error("through-65 gate contradicts complete leaf");
  cout<<"POLE "<<p<<' '<<q<<" spectrum="<<m<<" list";for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(a[i]&B(j))cout<<' '<<i<<','<<j;cout<<'\n';
  for(int l=2;l<N;l++)if(m&B(l)){cout<<"PATH "<<l;for(int v:wit[l])cout<<' '<<v;cout<<'\n';}
  ++leaves;
 }
 void chords(int from){work();output();if(minimal)return;for(int key=from;key<N*N;key++){int i=key/N,j=key%N;if(i>=j||!earok(i,j,1))continue;join(i,j);if(canonical_root()&&histories())chords(key+1);cut(i,j);}}
 bool permitted(int slot){return route_moves.size()>=prefix.size()||prefix[route_moves.size()]==slot;}
 void descend(int slot){
  if(frontier&&route_moves.size()==prefix.size()){cout<<"CHILD "<<slot<<'\n';return;}
  route_moves.push_back(slot);search();route_moves.pop_back();
 }
 void search(){work();if(route_moves==prefix)reached=true;
  int u=-1;for(int i=0;i<n;i++)if(deg(i)==2&&!(ports&B(i))){u=i;break;}
  if(u<0){++cands;if(n==N){if(pc(ports)!=2)throw logic_error("D33 deletion gate contradicts a complete leaf");
    if(frontier&&reached)throw logic_error("positive leaf must be run without frontier mode");
    chords(0);}return;}
  if(permitted(0)&&pc(ports)<2&&!(ports&a[u])){bool can=true;for(U r=a[u];r;r&=r-1)if(deg(lo(r))>3)can=false;if(can){ports|=B(u);descend(0);ports^=B(u);}}
  array<U,N> spectrum{};
  if(early_enabled){
   array<U,N> pending{};int left=0;
   for(int d=1;d<=N-n+1;d++)for(int v=0;v<n;v++)if(permitted(1+d*N+v)&&available(u,v,d)){pending[v]|=B(d);++left;}
   if(left)early_profile(u,0,B(u),spectrum,pending,left);
  }else if(profile_enabled)profile(u,0,B(u),spectrum);
  for(int d=1;d<=N-n+1;d++)for(int v=0;v<n;v++)if(permitted(1+d*N+v))ear(u,v,d,false,profile_enabled?&spectrum:nullptr);
 }
};
int main(int argc,char**argv)try{if(argc<8||argc>10)throw invalid_argument("usage: pole_ear RIM DST EAR_LEN (all|minimal) NODES PATH_STEPS SECONDS [PREFIX_CSV|-] [frontier]");
 int c=stoi(argv[1]),v=stoi(argv[2]),d=stoi(argv[3]);string mode=argv[4];if(c<23||c>34||c==32||v<1||v>c/2||d<1||d>2||d>35-c||(mode!="all"&&mode!="minimal"))throw invalid_argument("invalid prefix");
 Solver s(c,mode=="minimal",stoull(argv[5]),stoull(argv[6]),stoi(argv[7]));
 s.root_v=v;s.root_d=d;
 if(argc>=9&&string(argv[8])!="-"){istringstream in(argv[8]);string item;while(getline(in,item,',')){int slot=stoi(item);if(slot<0||slot>1+N*N+N)throw invalid_argument("invalid prefix slot");s.prefix.push_back(slot);}}
 if(argc==10){if(string(argv[9])!="frontier")throw invalid_argument("mode must be frontier");s.frontier=true;}
 auto t=chrono::steady_clock::now();string status="CLOSED";try{s.ear(0,v,d,true);}catch(const Limit&){status="CAP";}
 if(status=="CLOSED"&&!s.prefix.empty()&&!s.reached)throw logic_error("specified prefix was not a retained child");
 if(status=="CLOSED"&&s.frontier)status="FRONTIER";
 cout<<"STATUS "<<status<<" rim="<<c<<" dst="<<v<<" ear="<<d<<" mode="<<mode<<" nodes="<<s.nodes<<" path_steps="<<s.steps<<" attempts="<<s.attempted<<" cycle_or_rim_rejects="<<s.reject<<" historical_rejects="<<s.historical_reject<<" root_rejects="<<s.root_reject<<" deficit_leaves="<<s.cands<<" positive="<<s.leaves<<" wall="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" prefix="<<(argc>=9?argv[8]:"-")<<'\n';
 return 0;
}catch(const exception&e){cerr<<"FAIL "<<e.what()<<'\n';return 1;}
