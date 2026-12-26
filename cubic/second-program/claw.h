// claw.h - exact solver for the star game on boards whose dots have degree 1 or 3 ("claw game").
// Core dots 0..s-1 have exactly three lines each; lines to leaves are private pendant lines.
// Alice (red) first. For >= 4 dots: Alice wins iff at the end some core dot has 3 red lines and no core dot has 3 blue lines.
// Written from the rules. LEM switches on the two lemmas (B: two hot dots joined by a free alive path, C: safe components), to be checked against LEM=0.
#pragma once
#define NOMINMAX
#define _CRT_SECURE_NO_WARNINGS
#include <windows.h>
#include <intrin.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <unordered_map>
typedef uint64_t u64; typedef uint32_t u32;
static inline int pc(u32 x){ return (int)__popcnt(x); }
static inline int low(u32 x){ unsigned long j; _BitScanForward(&j,x); return (int)j; }
enum{ F=0,R=1,B=2,D=3 };
struct Claw{
  int s=0,L=0; int eu[32],ew[32];      // ew=-1: leaf line
  u32 at[24];                          // lines at dot
  int LEM=1; int MODE=0;               // MODE 0: real game. 1: Bob only has to prevent red claws (pure Breaker). 2: Alice only has to prevent blue claws (pure: Bob wins iff he gets a blue claw)
  u64 nodes=0;
  struct St{ u32 fr; u64 ty; bool rc; };
  std::unordered_map<u64,char> memo[4];
  void init(int s_,const std::vector<std::pair<int,int>>&E){ s=s_; L=0; for(int i=0;i<24;i++) at[i]=0; int deg[24]={0};
    for(auto&e:E){ eu[L]=e.first; ew[L]=e.second; at[e.first]|=1u<<L; at[e.second]|=1u<<L; deg[e.first]++; deg[e.second]++; L++; }
    for(int v=0;v<s;v++) while(deg[v]<3){ eu[L]=v; ew[L]=-1; at[v]|=1u<<L; deg[v]++; L++; }
    for(auto&m:memo) m.clear(); nodes=0; }
  static inline int T(const St&p,int v){ return (int)((p.ty>>(2*v))&3); }
  static inline void setT(St&p,int v,int t){ p.ty=(p.ty&~(3ull<<(2*v)))|((u64)t<<(2*v)); }
  // returns 0 undecided, 1 Bob, 2 Alice ; col 0 = Alice, 1 = Bob
  int play(St&p,int e,int col){
    p.fr&=~(1u<<e); int own=col?B:R;
    for(int k=0;k<2;k++){ int v=k?ew[e]:eu[e]; if(v<0) continue; int t=T(p,v); if(t==F){ t=own; setT(p,v,t);} else if(t!=own){ if(t!=D) setT(p,v,D); t=D; }
      if(t==own && !(p.fr&at[v])){ if(col) return 1; p.rc=true; setT(p,v,D);} }
    return 0;
  }
  int norm(St&p){
    bool ra=false,ba=false; u32 rel=0;
    for(int v=0;v<s;v++){ int t=T(p,v); if(p.rc&&t==R){ setT(p,v,D); t=D; } if(t==D) continue; if(MODE==1&&t==B){ setT(p,v,D); continue; }
      if(t!=B) ra=true; if(t!=R) ba=true; rel|=at[v]; }
    p.fr&=rel;
    if(MODE==0){ if(!p.rc&&!ra) return 1; if(!ba&&p.rc) return 2; }
    if(MODE==1){ if(p.rc) return 2; if(!ra) return 1; }
    if(MODE==2){ if(!ba) return 2; }
    if(!p.fr) return MODE==2?2:(p.rc?2:1);
    return 0;
  }
  // component data on the graph of dots with type F or X (X=R or B) along free lines
  bool twoHot(const St&p,int X){ // some component has >=2 dots of type X (with two free lines each or one)
    u32 seen=0; for(int v=0;v<s;v++){ int t=T(p,v); if((t!=F&&t!=X)||((seen>>v)&1)) continue; int hot=0; u32 st=1u<<v; seen|=st; while(st){ int a=low(st); st&=st-1; if(T(p,a)==X) hot++; u32 b=p.fr&at[a]; while(b){ int e=low(b); b&=b-1; int w=eu[e]==a?ew[e]:eu[e]; if(w<0||((seen>>w)&1)) continue; int tw=T(p,w); if(tw!=F&&tw!=X) continue; seen|=1u<<w; st|=1u<<w; } } if(hot>=2) return true; }
    return false; }
  bool safeC(const St&p,int X){ // every component: hot<=1 and cyc+hot<=2 and no dot with a single free line
    u32 seen=0; for(int v=0;v<s;v++){ int t=T(p,v); if((t!=F&&t!=X)||((seen>>v)&1)) continue; int hot=0,nv=0,ne2=0; u32 st=1u<<v; seen|=st; while(st){ int a=low(st); st&=st-1; nv++; if(T(p,a)==X){ hot++; if(pc(p.fr&at[a])<2) return false; } u32 b=p.fr&at[a]; while(b){ int e=low(b); b&=b-1; int w=eu[e]==a?ew[e]:eu[e]; if(w<0) continue; int tw=T(p,w); if(tw!=F&&tw!=X) continue; ne2++; if((seen>>w)&1) continue; seen|=1u<<w; st|=1u<<w; } } int c=ne2/2-nv+1; if(hot>=2||c+hot>2) return false; }
    return true; }
  int value(St p,int turn){
    int v=norm(p); if(v) return v;
    // urgent lines
    u32 ub=0,ur=0; for(int d=0;d<s;d++){ int t=T(p,d); u32 f=p.fr&at[d]; if(t==B&&pc(f)==1) ub|=f; if(t==R&&pc(f)==1) ur|=f; }
    if(MODE!=1){ if(turn==1&&ub) return 1; if(turn==0&&(ub&(ub-1))) return 1; }
    if(MODE==1){ if(turn==0&&ur) return 2; if(turn==1&&(ur&(ur-1))) return 2; }
    if(LEM){
      if(MODE!=1&&turn==1&&twoHot(p,B)) return 1;
      if(MODE==1&&turn==0&&twoHot(p,R)) return 2;
      if(MODE!=2&&!p.rc&&turn==0&&safeC(p,R)) return 1;
      if(MODE==2&&turn==1&&safeC(p,B)) return 2;
    }
    u64 key=(u64)p.fr*0x9E3779B97F4A7C15ull ^ (p.ty*0xC2B2AE3D27D4EB4Full); key^=key>>29; // mixed, then exact check below through second table index
    u64 k=((u64)p.fr)^(p.ty<<32); (void)key; u64 kk=k*0xD6E8FEB86659FD93ull; kk^=(p.ty>>32)*0x9E3779B97F4A7C15ull; // s<=16 keeps k exact
    if(s<=16) kk=k;
    auto&M=memo[turn+2*(p.rc?1:0)]; auto it=M.find(kk); if(it!=M.end()) return it->second;
    nodes++;
    int win=turn?1:2, res=3-win; u32 mv=p.fr;
    if(turn==0&&ub&&MODE!=1) mv=ub; if(turn==1&&ur&&MODE==1) mv=ur;
    // order: lines with more alive own-coloured ends first
    int ord[32],sc[32],c=0; u32 b=mv; while(b){ int e=low(b); b&=b-1; int q=0; for(int j=0;j<2;j++){ int d=j?ew[e]:eu[e]; if(d<0) continue; int t=T(p,d); if(t==(turn?B:R)) q+=6; else if(t==F) q+=3; else if(t!=D) q+=4; } int i=c++; while(i>0&&sc[i-1]<q){ sc[i]=sc[i-1]; ord[i]=ord[i-1]; i--; } sc[i]=q; ord[i]=e; }
    for(int i=0;i<c;i++){ St q=p; int r=play(q,ord[i],turn); if(!r) r=value(q,1-turn); if(r==win){ res=win; break; } }
    M.emplace(kk,(char)res); return res;
  }
  St start(){ St p; p.fr=L==32?~0u:((1u<<L)-1); p.ty=0; p.rc=false; return p; }
};
