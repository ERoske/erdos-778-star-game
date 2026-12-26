// star3.h - exact solver for the star game on boards with degrees 1 and 3 (Alice wins iff there is a red claw at the end and no blue claw), up to 64 lines.
// Uses the pure attack solver of mb64.h for both colours: Bob to move and his pure attack works -> Bob wins; Alice to move and her pure attack does not work -> no red claw -> Bob wins.
#pragma once
#include "mb64.h"
struct Star{ MB m; std::vector<u64> tab; u64 mask; u64 zf[64],zr[64],zb[64],zt[4]; u64 nodes=0,limit=~0ull; bool over=false;
  struct P{ u64 fr,R,B; bool rc; }; // free lines, dots without blue line, dots without red line, red claw already there
  Star(int bits,int mbits):m(mbits){ tab.assign(1ull<<bits,0); mask=(1ull<<bits)-1; u64 x=0x123456789ABCDEFull; auto rnd=[&](){ x^=x<<13; x^=x>>7; x^=x<<17; return x*0x2545F4914F6CDD1Dull; }; for(auto&z:zf) z=rnd(); for(auto&z:zr) z=rnd(); for(auto&z:zb) z=rnd(); for(auto&z:zt) z=rnd(); }
  void init(int s,const std::vector<std::pair<int,int>>&E){ m.init(s,E); std::fill(tab.begin(),tab.end(),0); nodes=0; over=false; }
  P start(){ P p; p.fr=m.L==64?~0ull:(1ull<<m.L)-1; p.R=p.B=(1ull<<m.s)-1; p.rc=false; return p; }
  // returns true if the mover completes a claw
  bool play(P&p,int e,int turn){ p.fr&=~(1ull<<e); bool cl=false; for(int k=0;k<2;k++){ int v=k?m.ew[e]:m.eu[e]; if(v<0) continue; if(turn==0) p.B&=~(1ull<<v); else p.R&=~(1ull<<v); u64 own=turn==0?p.R:p.B; if(((own>>v)&1)&&!(p.fr&m.at[v])) cl=true; } return cl; }
  // Lemma 2 and dead lines: dots with two free lines to leaves or finished dots are finished
  void norm(P&p){ for(bool ch=true;ch;){ ch=false; u64 al=p.R|p.B; for(u64 a=al;a;a&=a-1){ int v=low(a); int k=0; for(u64 b=p.fr&m.at[v];b;b&=b-1){ int w=m.oth(low(b),v); if(w<0||!((al>>w)&1)) k++; } if(k>=2){ p.R&=~(1ull<<v); p.B&=~(1ull<<v); al&=~(1ull<<v); ch=true; } } } u64 rel=0; for(u64 a=p.R|p.B;a;a&=a-1) rel|=m.at[low(a)]; p.fr&=rel; }
  // 1 = Bob wins, 2 = Alice wins. turn 0 = Alice, 1 = Bob
  int value(P p,int turn){ norm(p);
    if(turn==1){ if(m.mwin(p.fr,p.B)) return 1; if(p.rc) return 2; }
    else { if(p.rc) return m.holds(p.fr,p.B)?2:1; if(!m.mwin(p.fr,p.R)) return 1; }
    u64 h=zt[turn]; for(u64 b=p.fr;b;b&=b-1) h^=zf[low(b)]; for(u64 a=p.R;a;a&=a-1) h^=zr[low(a)]; for(u64 a=p.B;a;a&=a-1) h^=zb[low(a)]; u64 tag=h&~3ull; u64&sl=tab[(h>>20)&mask]; if((sl&~3ull)==tag&&(sl&3)) return (int)(sl&3); if(++nodes>limit){ over=true; return 1; }
    u64 tb=0,tr=0; for(u64 a=p.B;a;a&=a-1){ u64 f=p.fr&m.at[low(a)]; if(pc(f)==1) tb|=f; } for(u64 a=p.R;a;a&=a-1){ u64 f=p.fr&m.at[low(a)]; if(pc(f)==1) tr|=f; }
    u64 skip=0; { u64 al=p.R|p.B; for(u64 b=p.fr&~(tb|tr);b;b&=b-1){ int e=low(b),x=m.eu[e],y=m.ew[e]; bool X=x>=0&&((al>>x)&1),Y=y>=0&&((al>>y)&1); if(X&&Y) continue; int v=X?x:y; if(pc(p.fr&m.at[v])>=2) skip|=1ull<<e; } }
    int res; if(turn==0){ // Alice; Bob's threats first
      res=1; if(!(tb&(tb-1))){ u64 mv=tb?tb:p.fr&~skip; for(int pass=0;pass<2&&res==1;pass++) for(u64 b=mv;b;b&=b-1){ int e=low(b); int a=m.eu[e],c=m.ew[e]; int sc=0; for(int v:{a,c}) if(v>=0&&((p.R>>v)&1)) sc+=pc(p.fr&m.at[v])<3?2:1; if((pass==0)!=(sc>=2)) continue; P q=p; if(play(q,e,0)) q.rc=true; if(value(q,1)==2){ res=2; break; } if(over) return 1; } } }
    else { res=2; for(int pass=0;pass<3&&res==2;pass++) for(u64 b=p.fr&~skip;b;b&=b-1){ int e=low(b); bool t=(tr>>e)&1; int a=m.eu[e],c=m.ew[e]; int sc=0; for(int v:{a,c}) if(v>=0){ if(((p.R>>v)&1)&&pc(p.fr&m.at[v])<3) sc+=2; if(((p.B>>v)&1)&&pc(p.fr&m.at[v])<3) sc+=2; } int cls=t?0:sc>=2?1:2; if(cls!=pass) continue; P q=p; if(play(q,e,1)) { res=1; break; } if(value(q,0)==1){ res=1; break; } if(over) return 1; } }
    tab[(h>>20)&mask]=tag|(u64)res; return res; }
};
