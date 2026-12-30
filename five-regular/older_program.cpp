// The star game on 5-regular graphs: the first version of the program, kept the way it was (short names, long lines). five_regular.cpp was
// written later, from scratch, and is the one to read. Both use the same idea, so this is a check of the programming, not of the idea.
//
//   older_program any  GRAPHS.txt PART PARTS DEPTH          is there a winning answer to every first line? (DEPTH = 6)
//   older_program stat GRAPHS.txt PART PARTS DEPTH [MAX]    the same, with a table of which answers win
//
// The graphs are text, one per line: 0-1 0-2 ... (five_regular text writes them). Compile: g++ -O2 -std=c++17 older_program.cpp -o older_program
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <string>
#ifdef _MSC_VER
#include <intrin.h>
#else
static inline uint64_t __popcnt64(uint64_t x) { return (uint64_t)__builtin_popcountll(x); }
static inline unsigned char _BitScanForward64(unsigned long* i, uint64_t x) { if (!x) return 0; *i = (unsigned long)__builtin_ctzll(x); return 1; }
static inline uint64_t _rotl64(uint64_t x, int k) { return x << k | x >> (64 - k); }
#endif
using namespace std; typedef uint64_t U; static inline int pc(U x){return (int)__popcnt64(x);} static inline int lo(U x){unsigned long i;_BitScanForward64(&i,x);return (int)i;}
static const int MN=26; int n,m; int E[64][2]; U inc[MN]; int nb[MN][MN];
struct P{U F,B,R; uint8_t b[MN],r[MN];};
static inline void red(P&p,int l){U t=1ull<<l;p.F&=~t;p.R|=t;p.r[E[l][0]]++;p.r[E[l][1]]++;}
static inline void blu(P&p,int l){U t=1ull<<l;p.F&=~t;p.B|=t;p.b[E[l][0]]++;p.b[E[l][1]]++;}
static inline bool thr(int b,int r){return (b==2&&r==0)||(b==3&&r<=1);}
static inline int oth(int l,int v){return E[l][0]^E[l][1]^v;}
// every dot without blue gets 2 free lines of its own, none of them in res
int own[64]; bool aug(int v,U&vis,U fr){U t=inc[v]&fr&~vis;while(t){int l=lo(t);t&=t-1;if(vis>>l&1)continue;vis|=1ull<<l;if(own[l]<0||aug(own[l],vis,fr)){own[l]=v;return true;}}return false;}
U nPairs=0,nAug=0;
bool pairsOK(const P&p,U res){nPairs++;U fr=p.F&~res;int need[MN];unsigned X=0;for(int v=0;v<n;v++)if(!p.b[v])X|=1u<<v;U in=0;// lines inside X
 for(U t=fr;t;t&=t-1){int l=lo(t);if((X>>E[l][0]&1)&&(X>>E[l][1]&1))in|=1ull<<l;}
 unsigned q=0;for(int v=0;v<n;v++)if(X>>v&1){int ex=pc(inc[v]&fr&~in);need[v]=ex>=2?0:2-ex;if(!need[v])q|=1u<<v;}
 while(q){int v=lo(q);q&=q-1;X&=~(1u<<v);for(U t=inc[v]&in;t;t&=t-1){int l=lo(t),w=oth(l,v);in&=~(1ull<<l);if(X>>w&1&&need[w]&&!--need[w])q|=1u<<w;}}
 bool easy=true;for(unsigned t=X;t;t&=t-1){int v=lo(t),d=pc(inc[v]&in);if(d<need[v])return false;if(d/2<need[v])easy=false;}if(easy)return true;nAug++;
 memset(own,-1,sizeof own);for(unsigned t=X;t;t&=t-1){int v=lo(t);for(int k=0;k<need[v];k++){U vis=0;if(!aug(v,vis,in))return false;}}return true;}
// Bob completes dot v (Alice to move afterwards)
bool cash(const P&p,int v){int b=p.b[v],r=p.r[v];U f=inc[v]&p.F;if(b>=4)return pairsOK(p,0);if(b==3&&r==0)return pairsOK(p,f);if(b==3&&r==1&&f){P q=p;blu(q,lo(f));return pairsOK(q,0);}
 if(b==2&&r==0){for(U t=f;t;t&=t-1){P q=p;blu(q,lo(t));if(pairsOK(q,f&~(t&-(int64_t)t)))return true;}}return false;}
struct TE{U k;uint8_t d;uint8_t w;uint32_t g;}; static TE*TT; static const U TM=(1u<<20)-1; uint32_t gen=0; U nodes=0,lim=0; bool over=false;
static inline U key(const P&p){U x=p.B*0x9E3779B97F4A7C15ull^_rotl64(p.R,31)*0xC2B2AE3D27D4EB4Full;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;x^=x>>32;return x;}
bool bobT(P&p,int d);
// Alice to move; set T of dots Bob threatens (at least one). d = forcing moves Bob still has
bool alice(P&p,int d,int depthG=0){int T[MN],k=0;for(int v=0;v<n;v++)if(thr(p.b[v],p.r[v])&&(inc[v]&p.F))T[k++]=v;if(!k)return false;
 // order: answers at the first threatened dot, then the rest
 U ans=inc[T[0]]&p.F;for(int pass=0;pass<2;pass++){U s=pass?p.F&~ans:ans;for(;s;s&=s-1){int l=lo(s);P q=p;red(q,l);int o0=E[l][0],o1=E[l][1];bool h0=!q.b[o0]&&q.r[o0]==4,h1=!q.b[o1]&&q.r[o1]==4;
   if((!q.b[o0]&&q.r[o0]==5)||(!q.b[o1]&&q.r[o1]==5))return false;
   if(h0||h1){U a=h0?inc[o0]&q.F:0,c=h1?inc[o1]&q.F:0;if(a&&c&&a!=c)return false;blu(q,lo(a|c));bool any=false;for(int v=0;v<n;v++)if(q.b[v]>=4||(thr(q.b[v],q.r[v])&&(inc[v]&q.F)))any=true;if(!any)return false;/* she keeps the move with no threat left: not counted */
     bool done=false;for(int v=0;v<n;v++)if(q.b[v]>=4||(q.b[v]==3&&q.r[v]==0))if(cash(q,v)){done=true;break;}if(done)continue;if(depthG>3||!alice(q,d,depthG+1))return false;continue;}
   bool ok=false;for(int i=0;i<k&&!ok;i++)if(thr(q.b[T[i]],q.r[T[i]])&&(inc[T[i]]&q.F)&&cash(q,T[i]))ok=true;
   if(!ok&&!bobT(q,d))return false;}}
 return true;}
bool bobT(P&p,int d){if(over)return false;if(lim&&++nodes>lim){over=true;return false;}
 for(int v=0;v<n;v++)if(!p.b[v]&&p.r[v]>=4)return false;
 if(d<=0)return false;U h=key(p);TE&t=TT[h&TM];if(t.g==gen&&t.k==h){if(t.w)return true;if(t.d>=d)return false;}
 int mv[64],sc[64],k=0;for(U s=p.F;s;s&=s-1){int l=lo(s),u=E[l][0],v=E[l][1];bool a=thr(p.b[u]+1,p.r[u]),c=thr(p.b[v]+1,p.r[v]);if(!a&&!c)continue;int x;if(a&&c)x=0;else{int z=a?u:v,w=a?v:u;// z threatened, w the new end
    x=10;if(p.b[w]==0&&p.r[w]==0){x=6;// next double threat: a free line from w to another dot that could be threatened
      for(U q=inc[w]&p.F&~(1ull<<l);q;q&=q-1){int y=oth(lo(q),w);if(y!=z&&thr(p.b[y]+1,p.r[y]))x=1;}}else if(p.b[w]==1&&p.r[w]==1)x=5;if(p.b[z]==2)x+=1;}
   mv[k]=l;sc[k++]=x;}
 for(int i=0;i<k;i++){int j=i;for(int q=i+1;q<k;q++)if(sc[q]<sc[j])j=q;swap(mv[i],mv[j]);swap(sc[i],sc[j]);if(d==1&&sc[i]>0)break;P q=p;blu(q,mv[i]);if(alice(q,d-1)){t.k=h;t.g=gen;t.w=1;t.d=(uint8_t)d;return true;}if(over)return false;}
 TE&t2=TT[h&TM];t2.k=h;t2.g=gen;t2.w=0;t2.d=(uint8_t)d;return false;}
int lastBad=-1; bool firstMove(const P&p0,int f,int D){P p=p0;blu(p,f);int ord[64],k=0;if(lastBad>=0&&(p.F>>lastBad&1))ord[k++]=lastBad;
 for(U s=p.F&(inc[E[f][0]]|inc[E[f][1]]);s;s&=s-1)if(lo(s)!=lastBad)ord[k++]=lo(s);for(U s=p.F&~(inc[E[f][0]]|inc[E[f][1]]);s;s&=s-1)if(lo(s)!=lastBad)ord[k++]=lo(s);
 for(int i=0;i<k;i++){P q=p;red(q,ord[i]);int g=ord[i];bool h=false;bool ok=false;for(int d=1;d<=D;d++){if(bobT(q,d)){ok=true;break;}if(over)return false;}if(!ok){lastBad=g;return false;}}return true;}
bool load(char*s){vector<array<int,2>> e;int a,b,c;n=0;while(sscanf(s,"%d-%d%n",&a,&b,&c)==2){e.push_back({a,b});n=max(n,max(a,b)+1);s+=c;while(*s==' ')s++;}m=(int)e.size();if(!m)return false;memset(inc,0,sizeof inc);memset(nb,-1,sizeof nb);for(int i=0;i<m;i++){E[i][0]=e[i][0];E[i][1]=e[i][1];for(int k=0;k<2;k++)inc[e[i][k]]|=1ull<<i;nb[e[i][0]][e[i][1]]=nb[e[i][1]][e[i][0]]=i;}return true;}
int main(int ac,char**av){string w=av[1];TT=(TE*)calloc(TM+1,sizeof(TE));FILE*fp=fopen(av[2],"r");U part=atoi(av[3]),parts=atoi(av[4]);int D=atoi(av[5]);long long maxg=ac>6?atoll(av[6]):1ll<<60;char*buf=(char*)malloc(1<<16);U id=0;long long gs=0,open=0,none=0;map<array<int,4>,array<long long,3>> st;int shown=0;
 while(fgets(buf,1<<16,fp)&&gs<maxg){if((id++)%parts!=part)continue;if(!load(buf))continue;gs++;
  for(int e=0;e<m;e++){open++;int a=E[e][0],b=E[e][1];P p;memset(&p,0,sizeof p);p.F=(m==64?~0ull:(1ull<<m)-1);red(p,e);
   struct Q{int s,f,iu,iv,cn,ds;};vector<Q> c;for(int f=0;f<m;f++)if(f!=e){int u=E[f][0],v=E[f][1];if(u==a||u==b||v==a||v==b)continue;auto J=[&](int x,int y){return nb[x][y]>=0;};int iu=J(u,a)+J(u,b),iv=J(v,a)+J(v,b);if(iu<iv)swap(iu,iv);int cn=0;for(int z=0;z<n;z++)cn+=(z!=a&&z!=b&&z!=u&&z!=v&&J(u,z)&&J(v,z));c.push_back({iu*4+iv*4+cn,f,iu,iv,cn,0});}
   sort(c.begin(),c.end(),[](const Q&x,const Q&y){return x.s<y.s;});bool any=false;lastBad=-1;
   for(auto&q:c){gen++;nodes=0;lim=3000000;over=false;bool ok=firstMove(p,q.f,D);any|=ok;if(w=="stat"){auto&x=st[{q.iu,q.iv,q.cn,0}];x[over?2:ok]++;if(!ok&&!over&&q.iu+q.iv==0&&shown<6){shown++;printf("fails: e=%d-%d f=%d-%d g=%d-%d in %s",a,b,E[q.f][0],E[q.f][1],E[lastBad][0],E[lastBad][1],buf);}}else if(ok)break;}
   if(!any){none++;if(w=="any")printf("NONE e=%d-%d in %s",a,b,buf);}}
  if(w=="stat"&&gs%50==0)fflush(stdout);}
 printf("n=%d part %llu/%llu D=%d graphs %lld openings %lld no winning first move %lld | pairs tests %llu aug %llu\n",n,part,parts,D,gs,open,none,nPairs,nAug);
 for(auto&x:st)printf(" next to a,b: %d %d, common %d: win %lld fail %lld open %lld\n",x.first[0],x.first[1],x.first[2],x.second[1],x.second[0],x.second[2]);}
