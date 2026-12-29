// rules.cpp: the test of Section 10.2 of Star-game-cubic-graphs.pdf (Version 2) word for word; no simplification of positions, no pruning except stopping at the first alternative that works.
// usage: rules parts-6.txt 22   (Lemma 9 (b), (c), (d) for all parts with 6 vertices, both ways round, and for the diamond; A=1 B=1 means: good with either player to move)
//        rules parts-8.txt 24   (the parts with 8 vertices, about 2 minutes)
// A line of the input: name | outer edges, edges of X, edges of Y | red sets of X | blue sets of X | red sets of Y | blue sets of Y | coloured edges of X | of Y.  Up to 28 edges in X and Y together.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <sstream>
#include <fstream>
#include <chrono>
#include <cstring>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
struct Full{};
struct R4{ int K,nx,ny; vector<u32> XR,XB,YR,YB; u32 FX,FY,KM; vector<u64> T; u64 mask=0,cnt=0; bool ex=true;
  u64* slot(u64 k){ u64 h=k*0x9E3779B97F4A7C15ull; h^=h>>29; h*=0xD6E8FEB86659FD93ull; h^=h>>32; u64 i=h&mask; while(T[i]&&(T[i]>>2)!=k) i=(i+1)&mask; return &T[i]; }
  int get(u64 k){ return (int)(*slot(k)&3); } void put(u64 k,bool v){ if(cnt*4>=(mask+1)*3) throw Full(); u64*p=slot(k); if(!*p)cnt++; *p=k<<2|(v?1:2); }
  static bool done(const vector<u32>&S,u32 c){ for(u32 s:S) if((s&c)==s) return true; return false; }
  u64 key(u32 xr,u32 xb,u32 yr,u32 yb,u32 tag){ return ((((u64)xr<<nx|xb)<<ny|yr)<<ny|yb)<<6|tag; }   // 2(nx+ny)+6 <= 62 bits; tag 0..8: V with f, 60: A, 61: B, 62: attack Bob first, 63: attack Alice first
  bool atB(u32 r,u32 b){ if(done(XB,b)) return true; u64 k=key(r,b,0,0,62); int v=get(k); if(v) return v==1; bool w=false; for(u32 g=FX&~(r|b);g&&!w;g&=g-1) w=atA(r,b|(g&(0u-g))); put(k,w); return w; }
  bool atA(u32 r,u32 b){ if(done(XB,b)) return true; u32 f=FX&~(r|b); if(!f) return false; u64 k=key(r,b,0,0,63); int v=get(k); if(v) return v==1; bool w=true; for(u32 g=f;g&&w;g&=g-1) w=atB(r|(g&(0u-g)),b); put(k,w); return w; }
  bool cons(u32 xr,u32 xb,u32 yr,u32 yb){ return !(xr&KM&~yr)&&!(yb&KM&~xb); }
  bool A(u32 xr,u32 xb,u32 yr,u32 yb){ if(atA(xr,xb)) return true; if(!cons(xr,xb,yr,yb)) return false; u32 fx=FX&~(xr|xb),fy=FY&~(yr|yb); if(!fx&&!fy) return done(XB,xb)||!done(XR,xr)||done(YR,yr);
    u64 k=key(xr,xb,yr,yb,60); int v=get(k); if(v) return v==1; bool w=true;
    for(u32 g=fx;g&&w;g&=g-1){ u32 a=g&(0u-g),x=xr|a; if(atB(x,xb)) continue; if(a&KM&fy){ w=B(x,xb,yr|a,yb); continue; }                                   // (A1)
      bool o=false; for(u32 h=fx&~a;h&&!o;h&=h-1) o=A(x,xb|(h&(0u-h)),yr,yb); for(u32 h=fy;h&&!o;h&=h-1) o=B(x,xb,yr|(h&(0u-h)),yb); if(!o) o=A(x,xb,yr,yb)||B(x,xb,yr,yb); w=o; }
    for(u32 g=fy;g&&w;g&=g-1) w=V(xr,xb,yr,yb,g&(0u-g));                                                                                                       // (A2)
    put(k,w); return w; }
  bool B(u32 xr,u32 xb,u32 yr,u32 yb){ u64 k=key(xr,xb,yr,yb,61); int v=get(k); if(v) return v==1; bool w=V(xr,xb,yr,yb,0); for(u32 g=FY&~(yr|yb);g&&w;g&=g-1) w=V(xr,xb,yr,yb,g&(0u-g)); put(k,w); return w; }
  bool V(u32 xr,u32 xb,u32 yr,u32 yb,u32 f){ if(atB(xr,xb)) return true; u32 tag=0; while(f>>tag) tag++; u64 k=key(xr,xb,yr,yb,tag); int v=get(k); if(v) return v==1; bool w=false; u32 fx=FX&~(xr|xb),fy=FY&~(yr|yb);   // (V1)
    if(cons(xr,xb,yr,yb)){ if(!f) w=A(xr,xb,yr,yb);                                                                                                            // (V2)
      else if(!done(YB,yb|f)){ u32 y=yb|f; if(f&KM&fx) w=A(xr,xb|f,yr,y); for(u32 h=fy&~f;h&&!w;h&=h-1) w=B(xr,xb,yr|(h&(0u-h)),y); for(u32 h=fx;h&&!w;h&=h-1) w=A(xr,xb|(h&(0u-h)),yr,y); if(!w) w=A(xr,xb,yr,y); } }   // (V3)
    if(ex) for(u32 h=fx;h&&!w;h&=h-1){ u32 e=h&(0u-h); if(!atB(xr,xb|e)) continue; bool o=true; for(u32 g=fx&~e;g&&o;g&=g-1){ u32 c=g&(0u-g); o=atB(xr|c,xb|e)||(!(c&KM&fy)&&V(xr|c,xb|e,yr,yb,f)); } w=o; }                 // (V4)
    put(k,w); return w; } };
static vector<u32> sets(const string&t){ vector<u32> r; istringstream in(t); string w; while(in>>w){ u32 m=0; istringstream q(w); string x; while(getline(q,x,',')) m|=1u<<atoi(x.c_str()); r.push_back(m);} return r; }
int main(int ac,char**av){ ifstream in(av[1]); int lg=atoi(av[2]); string l; while(getline(in,l)){ vector<string> f; string w; istringstream q(l); while(getline(q,w,'|'))f.push_back(w); if(f.size()<6)continue; f.resize(8); R4 S; S.ex=ac<4; string name; {istringstream z(f[0]);z>>name;} {istringstream z(f[1]);z>>S.K>>S.nx>>S.ny;}
    if(S.nx+S.ny>28||S.ny>16){ printf("%s ? too big pos=0 s=0\n",name.c_str()); continue; } S.XR=sets(f[2]);S.XB=sets(f[3]);S.YR=sets(f[4]);S.YB=sets(f[5]); S.FX=(1u<<S.nx)-1;S.FY=(1u<<S.ny)-1;S.KM=(1u<<S.K)-1; u32 c[4]={0,0,0,0}; for(int s=0;s<2;s++){ istringstream z(f[6+s]); while(z>>w){int e=atoi(w.c_str()); c[2*s+(w.back()=='b')]|=1u<<e;} }
    S.mask=(1ull<<lg)-1; S.T.assign(1ull<<lg,0); auto t0=chrono::steady_clock::now(); try{ int a=S.A(c[0],c[1],c[2],c[3]),b=S.B(c[0],c[1],c[2],c[3]); double s=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); printf("%s A=%d B=%d pos=%llu s=%.2f\n",name.c_str(),a,b,(unsigned long long)S.cnt,s); }catch(Full&){ printf("%s ? table full pos=%llu s=%.2f\n",name.c_str(),(unsigned long long)S.cnt,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); } fflush(stdout); } }
