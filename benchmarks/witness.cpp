#define main search_main
#include "search.cpp"
#undef main
uint64_t visited=0, budget=0; vector<int> cur;
bool dfs(const G&g,int r,int v,int todo,U seen){
 if(++visited>budget)throw runtime_error("budget");
 if(!todo)return g.has(v,r);
 for(int i=0;i<g.d[v];i++){int w=g.a[v][i]; if(w>r && !(seen&g.bit[w])){cur.push_back(w);if(dfs(g,r,w,todo-1,seen|g.bit[w]))return true;cur.pop_back();}}
 return false;
}
int main(int n,char**a){
 if(n<4)return 2; auto g=load(a[1]);int L=stoi(a[2]);budget=stoull(a[3]);
 try{for(int r=0;r<g.n;r++){cur={r};if(dfs(g,r,r,L-1,g.bit[r])){cout<<"FOUND "<<L<<" nodes="<<visited<<" cycle=";for(int j:cur)cout<<j<<' ';cout<<'\n';return 0;}} cout<<"ABSENT "<<L<<" nodes="<<visited<<'\n';}catch(const exception&){cout<<"UNKNOWN "<<L<<" nodes="<<visited<<'\n';return 3;}
}
