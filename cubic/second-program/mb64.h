// mb64.h - PURE ATTACK (Maker-Breaker) claw game: the Maker wants a dot with all three lines his; nothing else counts.
// Dots have three lines each (leaf lines allowed, other end -1). State: free lines, dots alive for the Maker (no Breaker line). A dot alive with k free lines has 3-k Maker lines.
#pragma once
#define NOMINMAX
#define _CRT_SECURE_NO_WARNINGS
#include <windows.h>
#include <intrin.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <set>
typedef uint64_t u64; typedef uint32_t u32;
static inline int pc(u64 x){ return (int)__popcnt64(x); }
static inline int low(u64 x){ unsigned long j; _BitScanForward64(&j,x); return (int)j; }
struct MB{ int s=0,L=0; int eu[64],ew[64]; u64 at[64]; std::vector<u64> tab; u64 mask; u64 zf[64],zd[64]; u64 nodes=0; bool C3=true; u64 limit=~0ull; bool over=false;
  MB(int bits){ tab.assign(1ull<<bits,0); mask=(1ull<<bits)-1; u64 x=88172645463325252ull; auto rnd=[&](){ x^=x<<13; x^=x>>7; x^=x<<17; return x*0x2545F4914F6CDD1Dull; }; for(auto&z:zf) z=rnd(); for(auto&z:zd) z=rnd(); }
  void init(int s_,const std::vector<std::pair<int,int>>&E){ s=s_; L=0; int deg[64]={0}; for(int i=0;i<64;i++) at[i]=0; for(auto&e:E){ eu[L]=e.first; ew[L]=e.second; at[e.first]|=1ull<<L; if(e.second>=0){ at[e.second]|=1ull<<L; deg[e.second]++; } deg[e.first]++; L++; } for(int v=0;v<s;v++) while(deg[v]<3){ eu[L]=v; ew[L]=-1; at[v]|=1ull<<L; deg[v]++; L++; } std::fill(tab.begin(),tab.end(),0); nodes=0; over=false; }
  int oth(int e,int v){ return eu[e]==v?ew[e]:eu[e]; }
  // Maker to move: does he win?
  bool mwin(u64 fr,u64 al){
    for(bool ch=true;ch;){ ch=false; for(u64 a=al;a;a&=a-1){ int v=low(a); u64 b=fr&at[v]; if(pc(b)<2) return true; int k=0; while(b){ int e=low(b); b&=b-1; int w=oth(e,v); if(w<0||!((al>>w)&1)) k++; } if(k>=2){ al&=~(1ull<<v); ch=true; } } }
    u64 left=al; while(left){ int v0=low(left); u64 comp=1ull<<v0,st=comp; int hot=0,ne2=0; u64 cf=0; while(st){ int v=low(st); st&=st-1; u64 b=fr&at[v]; cf|=b; if(pc(b)==2) hot++; while(b){ int e=low(b); b&=b-1; int w=oth(e,v); if(w<0||!((al>>w)&1)) continue; ne2++; if(!((comp>>w)&1)){ comp|=1ull<<w; st|=1ull<<w; } } } left&=~comp; if(hot>=2) return true; int c=ne2/2-pc(comp)+1; if((hot<=1&&c+hot<=2)||(C3&&c==3&&hot==0)) continue; if(search(cf,comp)) return true; if(over) return false; }
    return false; }
  bool search(u64 fr,u64 al){ u64 h=0; for(u64 b=fr;b;b&=b-1) h^=zf[low(b)]; for(u64 a=al;a;a&=a-1) h^=zd[low(a)]; u64 tag=h&~3ull; u64&slot=tab[(h>>20)&mask]; if((slot&~3ull)==tag&&(slot&3)) return (slot&3)==2; if(++nodes>limit){ over=true; return false; }
    bool res=false; for(u64 b=fr;b&&!res;b&=b-1){ int e=low(b); if(skip(fr,al,e)) continue; if(!holds(fr&~(1ull<<e),al)) res=true; if(over) return false; }
    tab[(h>>20)&mask]=tag|(res?2:1); return res; }
  bool skip(u64 fr,u64 al,int e){ int a=eu[e],b=ew[e]; bool A=a>=0&&((al>>a)&1),Bb=b>=0&&((al>>b)&1); if(A&&Bb) return false; int v=A?a:b; return pc(fr&at[v])>=2; } // leaf lines are never needed if the dot has another free line (Lemma 1)
  u64 kill(u64 al,int e){ if(eu[e]>=0) al&=~(1ull<<eu[e]); if(ew[e]>=0) al&=~(1ull<<ew[e]); return al; }
  // Breaker to move: can he hold?
  bool holds(u64 fr,u64 al){ u64 th=0; for(u64 a=al;a;a&=a-1){ int v=low(a); u64 b=fr&at[v]; if(pc(b)==0) return false; if(pc(b)==1) th|=b; } if(th&(th-1)) return false; if(th){ int e=low(th); return !mwin(fr&~th,kill(al,e)); }
    u64 rel=0; for(u64 a=al;a;a&=a-1) rel|=at[low(a)]; for(u64 b=fr&rel;b;b&=b-1){ int e=low(b); if(skip(fr,al,e)) continue; if(!mwin(fr&~(1ull<<e),kill(al,e))) return true; if(over) return true; } return !(fr&rel); }
};
// all bridgeless connected cubic multigraphs on n dots (ear steps, canonical form by breadth-first labellings)
typedef std::vector<int> V;
static void canonAdd(int N,const V&A,std::set<V>&S){ V best; std::vector<int> nb[32]; int dg[32]; for(int i=0;i<N;i++){ dg[i]=0; for(int j=0;j<N;j++) if(A[i*N+j]) nb[i].push_back(j); }
  // code of an order: for each position the sorted list of (position, multiplicity) of earlier neighbours; compare adjacency rows directly
  struct Fr{ V ord; int pos; }; std::vector<Fr> st; for(int r=0;r<N;r++){ st.push_back({{r},0}); while(!st.empty()){ Fr f=st.back(); st.pop_back(); u32 in=0; for(int x:f.ord) in|=1u<<x; if((int)f.ord.size()==N){ V c; c.reserve(N*(N-1)/2); for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) c.push_back(A[f.ord[i]*N+f.ord[j]]); if(best.empty()||c>best) best=c; continue; } if(f.pos>=(int)f.ord.size()) continue; int a=f.ord[f.pos]; V nw; for(int b:nb[a]) if(!((in>>b)&1)) nw.push_back(b); std::sort(nw.begin(),nw.end()); do{ Fr g=f; g.pos++; for(int b:nw) g.ord.push_back(b); st.push_back(g); }while(std::next_permutation(nw.begin(),nw.end())); } }
  S.insert(best); }
static std::set<V> bridgeless(int target){ std::set<V> H; H.insert(V{3}); for(int n0=2;n0<target;n0+=2){ std::set<V> H2; int N=n0+2; for(auto&g:H){ std::vector<std::pair<int,int>> E; int c=0; for(int i=0;i<n0;i++) for(int j=i+1;j<n0;j++){ for(int k=0;k<g[c];k++) E.push_back({i,j}); c++; }
      for(size_t x=0;x<E.size();x++) for(size_t y=x;y<E.size();y++){ V A(N*N,0); auto add=[&](int a,int b){ A[a*N+b]++; A[b*N+a]++; }; int p=n0,r=n0+1; for(size_t z=0;z<E.size();z++) if(z!=x&&z!=y) add(E[z].first,E[z].second); if(x!=y){ add(E[x].first,p); add(p,E[x].second); add(E[y].first,r); add(r,E[y].second); add(p,r); } else { add(E[x].first,p); add(p,r); add(p,r); add(r,E[x].second); } canonAdd(N,A,H2); } } H=H2; } return H; }
static std::vector<std::pair<int,int>> linesOf(int N,const V&g){ std::vector<std::pair<int,int>> E; int c=0; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){ for(int k=0;k<g[c];k++) E.push_back({i,j}); c++; } return E; }
static std::string nm(const std::vector<std::pair<int,int>>&E){ std::string r; for(auto&x:E){ r+=' '; r+=(char)('a'+x.first); r+=(char)('a'+x.second);} return r; }
