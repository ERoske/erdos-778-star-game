// The second program for Sections 9 and 10: its own solver. Boards = red sets and blue sets (<=3 elements each), up to 128 elements, 128 sets per colour.
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <intrin.h>
typedef unsigned long long u64;
const int MX=128;
struct M{u64 a,b;};
static inline M operator&(M x,M y){return {x.a&y.a,x.b&y.b};}
static inline M operator|(M x,M y){return {x.a|y.a,x.b|y.b};}
static inline M operator~(M x){return {~x.a,~x.b};}
static inline bool operator==(M x,M y){return x.a==y.a&&x.b==y.b;}
static inline bool any(M x){return (x.a|x.b)!=0;}
static inline int pc(M x){return (int)(__popcnt64(x.a)+__popcnt64(x.b));}
static inline M bit(int i){return i<64?M{1ull<<i,0}:M{0,1ull<<(i-64)};}
static inline bool has(M x,int i){return i<64?(x.a>>i&1):(x.b>>(i-64)&1);}
static inline int low(M x){unsigned long k;if(x.a){_BitScanForward64(&k,x.a);return (int)k;}_BitScanForward64(&k,x.b);return 64+(int)k;}
static inline M drop(M x){if(x.a)x.a&=x.a-1;else x.b&=x.b-1;return x;}
static inline u64 mix(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
static inline void hset(M m,u64 salt,u64&h1,u64&h2){u64 y=mix(m.a+salt)*0x9E3779B97F4A7C15ull^mix(m.b+0x1234567ull*(salt+1));h1+=mix(y+0x1111);h2+=mix(y^0xC2B2AE3D27D4EB4Full);}

struct MB{ // Maker-Breaker, Maker wants a complete set. win1: Maker to move; returns a carrier (elements that are enough) or 0
 struct E{u64 k1,k2;M c;};
 std::vector<E> T;u64 tm,nodes=0;bool lemma=true;
 std::vector<E> T2;bool canon=true;
 MB(int lg){T.assign(1ull<<lg,E{0,0,{0,0}});T2=T;tm=(1ull<<lg)-1;}
 // colour refinement with individualisation: new name i belongs to element el[ord[i]]; key = hash of the renamed family (equal keys = isomorphic families)
 static int rename(const M*s0,int ns,int*el,int*ord,u64&h1,u64&h2){
  int id[128],n=0;M all={0,0};for(int i=0;i<ns;i++)all=all|s0[i];for(M t=all;any(t);t=drop(t)){id[low(t)]=n;el[n++]=low(t);}
  int s[MX][3],sk[MX];u64 c[128],d[128];for(int i=0;i<ns;i++){sk[i]=0;for(M t=s0[i];any(t);t=drop(t))s[i][sk[i]++]=id[low(t)];}
  for(int i=0;i<n;i++)c[i]=1;
  auto refine=[&](int rounds){for(int r=0;r<rounds;r++){for(int i=0;i<n;i++)d[i]=mix(c[i]+r);
    for(int i=0;i<ns;i++){u64 h=99+sk[i]*1000;for(int k=0;k<sk[i];k++)h+=mix(c[s[i][k]]*3+5);h=mix(h);for(int k=0;k<sk[i];k++)d[s[i][k]]+=mix(h^0xABCDEF);}
    memcpy(c,d,n*sizeof(u64));}};
  refine(5);
  for(int step=0;;step++){for(int i=0;i<n;i++)ord[i]=i;std::sort(ord,ord+n,[&](int a,int b){return c[a]!=c[b]?c[a]<c[b]:a<b;});
   int t=-1,bl=1000;for(int i=0;i<n;){int j=i;while(j<n&&c[ord[j]]==c[ord[i]])j++;if(j-i>1&&j-i<bl){bl=j-i;t=ord[i];}i=j;}
   if(t<0)break;c[t]=mix(c[t]+0x5555+step);refine(4);}
  int nw[128];for(int i=0;i<n;i++)nw[ord[i]]=i;h1=0;h2=1;for(int i=0;i<ns;i++){M m={0,0};for(int k=0;k<sk[i];k++)m=m|bit(nw[s[i][k]]);hset(m,55,h1,h2);}if(!h2)h2=1;return n;}
 M win1(const M*s0,int n0){
  M s[MX];int n=0;bool two=false;
  for(int i=0;i<n0;i++){int k=pc(s0[i]);if(k<=1)return s0[i];if(k==2)two=true;s[n++]=s0[i];}
  if(two)for(int i=0;i<n;i++)if(pc(s[i])==2){M p=s[i];int m=0,me=i;for(int j=0;j<n;j++){if(j!=i&&!any(p&~s[j]))continue;if(j==i)me=m;s[m++]=s[j];}n=m;i=me;}
  M occ[128];
  for(;;){
   if(!n)return {0,0};
   M all={0,0};for(int i=0;i<n;i++)all=all|s[i];
   for(M t=all;any(t);t=drop(t))occ[low(t)]={0,0};
   for(int i=0;i<n;i++){M bi=bit(i);for(M t=s[i];any(t);t=drop(t)){int x=low(t);occ[x]=occ[x]|bi;}}
   M dead={0,0};
   for(int i=0;i<n;i++){if(has(dead,i))continue;int e[3],k=0;for(M t=s[i];any(t);t=drop(t))e[k++]=low(t);
    if(occ[e[0]]==occ[e[1]])dead=dead|occ[e[0]];else if(k==3){if(occ[e[0]]==occ[e[2]])dead=dead|occ[e[0]];else if(occ[e[1]]==occ[e[2]])dead=dead|occ[e[1]];}}
   if(!any(dead))break;
   int m=0;for(int i=0;i<n;i++)if(!has(dead,i))s[m++]=s[i];n=m;
  }
  if(two){M seen={0,0},dup={0,0};for(int i=0;i<n;i++)if(pc(s[i])==2){dup=dup|(seen&s[i]);seen=seen|s[i];}
   if(any(dup)){int x=low(dup);M u={0,0};int c=0;for(int i=0;i<n&&c<2;i++)if(pc(s[i])==2&&has(s[i],x)){u=u|s[i];c++;}return u;}}
  M left={0,0};for(int i=0;i<n;i++)left=left|bit(i);
  while(any(left)){
   M comp=bit(low(left)),fr=comp;
   while(any(fr)){int i=low(fr);fr=drop(fr);for(M t=s[i];any(t);t=drop(t)){M o=occ[low(t)]&~comp;comp=comp|o;fr=fr|o;}}
   left=left&~comp;
   M cs[MX];int nc=0,h=0;bool lin=true;M el={0,0};
   for(M t=comp;any(t);t=drop(t)){int i=low(t);cs[nc++]=s[i];el=el|s[i];int e[3],k=0;for(M u=s[i];any(u);u=drop(u))e[k++]=low(u);
    if(k==2)h++;if(any(occ[e[0]]&occ[e[1]]&~bit(i)))lin=false;if(k==3&&(any(occ[e[0]]&occ[e[2]]&~bit(i))||any(occ[e[1]]&occ[e[2]]&~bit(i))))lin=false;}
   if(nc==1)continue;
   if(lin&&lemma){int E2=0;for(M t=el;any(t);t=drop(t)){int k=pc(occ[low(t)]);if(k>2){lin=false;break;}if(k==2)E2++;}
    if(lin){int c=E2-nc+1;if(h>=2)return path(cs,nc);if(c+2*h<=3)continue;}}
   M r=search(cs,nc);if(any(r))return r;
  }
  return {0,0};
 }
 M path(const M*s,int n){ // linear, connected, at least two 2-sets: carrier of a shortest path between two of them
  int st=-1;for(int i=0;i<n;i++)if(pc(s[i])==2){st=i;break;}
  int pre[MX],q[MX],qh=0,qt=0;for(int i=0;i<n;i++)pre[i]=-2;pre[st]=-1;q[qt++]=st;
  while(qh<qt){int i=q[qh++];if(i!=st&&pc(s[i])==2){M u={0,0};for(int j=i;j>=0;j=pre[j])u=u|s[j];return u;}
   for(int j=0;j<n;j++)if(pre[j]==-2&&any(s[i]&s[j])){pre[j]=i;q[qt++]=j;}}
  printf("path error\n");exit(1);
 }
 M search(const M*s,int n){
  u64 h1=0,h2=0;for(int i=0;i<n;i++)hset(s[i],7,h1,h2);if(!h2)h2=1;
  E&e0=T[h1&tm];if(e0.k1==h1&&e0.k2==h2)return e0.c;
  int el[128],ne=0,ord[128];u64 g1=0,g2=0;
  if(canon){ne=rename(s,n,el,ord,g1,g2);E&e2=T2[g1&tm];if(e2.k1==g1&&e2.k2==g2){M c={0,0};for(M t=e2.c;any(t);t=drop(t))c=c|bit(el[ord[low(t)]]);e0.k1=h1;e0.k2=h2;e0.c=c;return c;}}
  nodes++;
  M all={0,0};for(int i=0;i<n;i++)all=all|s[i];
  M occ[128];for(M t=all;any(t);t=drop(t))occ[low(t)]={0,0};
  for(int i=0;i<n;i++)for(M t=s[i];any(t);t=drop(t)){int x=low(t);occ[x]=occ[x]|bit(i);}
  int cand[128],sc[128],nc=0;
  for(M t=all;any(t);t=drop(t)){int x=low(t);M f=s[low(occ[x])];bool dom=false;
   for(M u=f;any(u);u=drop(u)){int y=low(u);if(y!=x&&!any(occ[x]&~occ[y])&&(!(occ[x]==occ[y])||y<x)){dom=true;break;}}
   if(dom)continue;int v=0;for(M u=occ[x];any(u);u=drop(u))v+=pc(s[low(u)])==2?10:1;cand[nc]=x;sc[nc++]=v;}
  for(int i=1;i<nc;i++){int c=cand[i],v=sc[i],j=i;for(;j>0&&sc[j-1]<v;j--){cand[j]=cand[j-1];sc[j]=sc[j-1];}cand[j]=c;sc[j]=v;}
  M res={0,0};
  for(int ci=0;ci<nc&&!any(res);ci++){
   int x=cand[ci];M bx=bit(x),f[MX],g[MX];M one={0,0};
   for(int i=0;i<n;i++){f[i]=s[i]&~bx;if(pc(f[i])==1)one=one|f[i];}
   if(pc(one)>=2){res=one|bx;break;}
   if(any(one)){int m=0;for(int i=0;i<n;i++)if(!any(f[i]&one))g[m++]=f[i];M r=win1(g,m);if(any(r))res=r|one|bx;continue;}
   M C=win1(f,n);if(!any(C))continue;
   M U=C|bx,reg=C;bool ok=true;
   while(any(reg)){int y=-1,best=-1;for(M t=reg;any(t);t=drop(t)){int z=low(t);int v=0;for(int i=0;i<n;i++)if(has(f[i],z))v+=pc(f[i])==2?5:1;if(v>best){best=v;y=z;}}
    M by=bit(y);int m=0;for(int i=0;i<n;i++)if(!any(f[i]&by))g[m++]=f[i];
    M r=win1(g,m);if(!any(r)){ok=false;break;}U=U|r;reg=reg&r;}
   if(ok)res=U;
  }
  E&e1=T[h1&tm];e1.k1=h1;e1.k2=h2;e1.c=res;
  if(canon){M c={0,0};for(int i=0;i<ne;i++)if(has(res,el[ord[i]]))c=c|bit(i);E&e2=T2[g1&tm];e2.k1=g1;e2.k2=g2;e2.c=c;}
  return res;
 }
 M win2(const M*s,int n){ // Breaker to move
  M C=win1(s,n);if(!any(C))return C;M U=C,reg=C,g[MX];
  while(any(reg)){int y=low(reg);int m=0;for(int i=0;i<n;i++)if(!has(s[i],y))g[m++]=s[i];M r=win1(g,m);if(!any(r))return r;U=U|r;reg=reg&r;}
  return U;}
};

struct Pos{int nr,nb;bool rd;M r[MX],b[MX];Pos():nr(0),nb(0),rd(false){}
 Pos(const Pos&o){nr=o.nr;nb=o.nb;rd=o.rd;memcpy(r,o.r,nr*sizeof(M));memcpy(b,o.b,nb*sizeof(M));}
 void red(M m){if(nr>=MX){printf("too many red\n");exit(1);}r[nr++]=m;}
 void blue(M m){if(nb>=MX){printf("too many blue\n");exit(1);}b[nb++]=m;}};

struct Star{ // true = Bob wins. Alice wins iff a red set is complete and no blue set is complete
 struct E{u64 k1,k2;};
 MB mb;std::vector<E> T;u64 tm,nodes=0,limit=0;bool over=false;
 Star(int lgmb,int lg):mb(lgmb){T.assign(1ull<<lg,E{0,0});tm=(1ull<<lg)-1;}
 static void takeA(Pos&P,int x){M bx=bit(x);int m=0;for(int i=0;i<P.nb;i++)if(!any(P.b[i]&bx))P.b[m++]=P.b[i];P.nb=m;
  for(int i=0;i<P.nr;i++){P.r[i]=P.r[i]&~bx;if(!any(P.r[i]))P.rd=true;}if(P.rd)P.nr=0;}
 static void takeB(Pos&P,int x){M bx=bit(x);int m=0;for(int i=0;i<P.nr;i++)if(!any(P.r[i]&bx))P.r[m++]=P.r[i];P.nr=m;
  for(int i=0;i<P.nb;i++)P.b[i]=P.b[i]&~bx;}
 static int sup(M*s,int n){for(int i=0;i<n;i++)if(pc(s[i])<=2){M p=s[i];int m=0,me=i;for(int j=0;j<n;j++){if(j!=i&&!any(p&~s[j]))continue;if(j==i)me=m;s[m++]=s[j];}n=m;i=me;}return n;}
 struct Occ{M r[128],b[128];M all;};
 static void occs(const Pos&P,Occ&o){M all={0,0};for(int i=0;i<P.nr;i++)all=all|P.r[i];for(int i=0;i<P.nb;i++)all=all|P.b[i];o.all=all;
  for(M t=all;any(t);t=drop(t)){int x=low(t);o.r[x]=o.b[x]={0,0};}
  for(int i=0;i<P.nr;i++)for(M t=P.r[i];any(t);t=drop(t)){int x=low(t);o.r[x]=o.r[x]|bit(i);}
  for(int i=0;i<P.nb;i++)for(M t=P.b[i];any(t);t=drop(t)){int x=low(t);o.b[x]=o.b[x]|bit(i);}}
 static void reduce(Pos&P,Occ&o){
  P.nr=sup(P.r,P.nr);P.nb=sup(P.b,P.nb);
  for(;;){occs(P,o);M dr={0,0},db={0,0};
   for(int c=0;c<2;c++){int n=c?P.nb:P.nr;M*s=c?P.b:P.r;for(int i=0;i<n;i++){if(has(c?db:dr,i))continue;int e[3],k=0;for(M t=s[i];any(t);t=drop(t))e[k++]=low(t);
     for(int u=0;u<k;u++)for(int v=u+1;v<k;v++)if(o.r[e[u]]==o.r[e[v]]&&o.b[e[u]]==o.b[e[v]]){dr=dr|o.r[e[u]];db=db|o.b[e[u]];}}}
   if(!any(dr)&&!any(db))return;
   int m=0;for(int i=0;i<P.nr;i++)if(!has(dr,i))P.r[m++]=P.r[i];P.nr=m;m=0;for(int i=0;i<P.nb;i++)if(!has(db,i))P.b[m++]=P.b[i];P.nb=m;}}
 static bool domd(const Pos&P,const Occ&o,int x){M f=any(o.r[x])?P.r[low(o.r[x])]:P.b[low(o.b[x])];
  for(M u=f;any(u);u=drop(u)){int y=low(u);if(y!=x&&!any(o.r[x]&~o.r[y])&&!any(o.b[x]&~o.b[y])&&(!(o.r[x]==o.r[y]&&o.b[x]==o.b[y])||y<x))return true;}return false;}
 static void split(const Pos&P,const Occ&o,std::vector<Pos>&out){M lr={0,0},lb={0,0};for(int i=0;i<P.nr;i++)lr=lr|bit(i);for(int i=0;i<P.nb;i++)lb=lb|bit(i);
  while(any(lr)||any(lb)){M cr={0,0},cb={0,0},el={0,0},fr;if(any(lr)){cr=bit(low(lr));fr=P.r[low(lr)];}else{cb=bit(low(lb));fr=P.b[low(lb)];}
   el=fr;while(any(fr)){int x=low(fr);fr=drop(fr);for(M t=o.r[x]&~cr;any(t);t=drop(t)){M n=P.r[low(t)]&~el;el=el|n;fr=fr|n;}cr=cr|o.r[x];
    for(M t=o.b[x]&~cb;any(t);t=drop(t)){M n=P.b[low(t)]&~el;el=el|n;fr=fr|n;}cb=cb|o.b[x];}
   lr=lr&~cr;lb=lb&~cb;out.emplace_back();Pos&Q=out.back();for(M t=cr;any(t);t=drop(t))Q.r[Q.nr++]=P.r[low(t)];for(M t=cb;any(t);t=drop(t))Q.b[Q.nb++]=P.b[low(t)];}}
 static void key(const Pos&P,u64 side,u64&h1,u64&h2){h1=side*0x55555;h2=side*0x77777+1;for(int i=0;i<P.nr;i++)hset(P.r[i],101,h1,h2);for(int i=0;i<P.nb;i++)hset(P.b[i],202,h1,h2);h1&=~1ull;}
 int look(u64 h1,u64 h2){E&e=T[(h1>>1)&tm];if((e.k1&~1ull)==h1&&e.k2==h2)return (int)(e.k1&1);return -1;}
 void put(u64 h1,u64 h2,bool v){E&e=T[(h1>>1)&tm];e.k1=h1|(v?1:0);e.k2=h2;}
 bool tick(){nodes++;if(limit&&nodes>limit)over=true;return over;}
 bool alice(Pos P){ // Alice to move
  if(over)return false;
  if(P.rd)return any(mb.win2(P.b,P.nb));
  Occ o;reduce(P,o);if(!P.nr)return true;
  std::vector<Pos> cs;split(P,o,cs);
  int k=-1,cnt=0;M C={0,0};
  for(size_t i=0;i<cs.size();i++)if(cs[i].nb){M c=mb.win1(cs[i].b,cs[i].nb);if(any(c)){cnt++;k=(int)i;C=c;}}
  if(cnt>=2)return true;
  if(cnt==0){for(auto&c:cs)if(!alice1(c))return false;return true;}
  u64 h1=0,h2=0;key(P,3,h1,h2);int v=look(h1,h2);if(v>=0)return v;if(tick())return false;
  bool res=true;M reg=C;
  while(any(reg)){int y=-1,best=-1;for(M t=reg;any(t);t=drop(t)){int z=low(t),w=0;for(M u=o.r[z];any(u);u=drop(u))w+=(pc(P.r[low(u)])<=2?6:2);w+=2*pc(o.b[z]);if(w>best){best=w;y=z;}}
   reg=reg&~bit(y);Pos Q=P;takeA(Q,y);M r=mb.win1(Q.b,Q.nb);if(any(r)){reg=reg&r;continue;}
   if(!bob(Q)){res=false;break;}}
  if(over)return false;
  put(h1,h2,res);return res;
 }
 bool alice1(const Pos&P){ // one component, reduced, Bob has no attack even moving first; Alice to move
  if(!P.nr)return true;
  for(int i=0;i<P.nr;i++)if(pc(P.r[i])<=1)return false;
  if(!any(mb.win1(P.r,P.nr)))return true;
  u64 h1=0,h2=0;key(P,1,h1,h2);int v=look(h1,h2);if(v>=0)return v;if(tick())return false;
  Occ o;occs(P,o);int cand[128],sc[128],nc=0;
  for(M t=o.all;any(t);t=drop(t)){int x=low(t);if(domd(P,o,x))continue;int w=0;for(M u=o.r[x];any(u);u=drop(u))w+=pc(P.r[low(u)])==2?8:2;w+=pc(o.b[x]);cand[nc]=x;sc[nc++]=w;}
  for(int i=1;i<nc;i++){int c=cand[i],w=sc[i],j=i;for(;j>0&&sc[j-1]<w;j--){cand[j]=cand[j-1];sc[j]=sc[j-1];}cand[j]=c;sc[j]=w;}
  bool res=true;for(int i=0;i<nc;i++){Pos Q=P;takeA(Q,cand[i]);if(!bob(Q)){res=false;break;}}
  if(over)return false;
  put(h1,h2,res);return res;
 }
 int why=0;
 bool bob(Pos P){ // Bob to move
  if(over)return false;
  if(any(mb.win1(P.b,P.nb)))return true;
  if(P.rd)return false;
  Occ o;reduce(P,o);if(!P.nr)return true;
  M C=mb.win1(P.r,P.nr);if(!any(C))return true;
  {M reg=C,g[MX];while(any(reg)){int y=low(reg);int m=0;for(int i=0;i<P.nr;i++)if(!has(P.r[i],y))g[m++]=P.r[i];M r=mb.win1(g,m);if(!any(r))return true;reg=reg&r;}}
  u64 h1=0,h2=0;key(P,2,h1,h2);int v=look(h1,h2);if(v>=0)return v;if(tick())return false;
  std::vector<Pos> cs;split(P,o,cs);
  if(cs.size()>1){std::vector<int> lost;for(size_t i=0;i<cs.size();i++)if(!alice1(cs[i])){lost.push_back((int)i);}
   if(over)return false;
   if(lost.empty()){put(h1,h2,true);return true;}
   for(int i:lost)if(!bob(cs[i])){if(over)return false;put(h1,h2,false);return false;}
   if(lost.size()==1){put(h1,h2,true);return true;}}
  int one=-1,n1=0;for(int i=0;i<P.nr;i++)if(pc(P.r[i])==1){one=low(P.r[i]);n1++;}
  int cand[128],sc[128],nc=0;
  for(M t=o.all;any(t);t=drop(t)){int x=low(t);if(domd(P,o,x))continue;int w=0;
   for(M u=o.r[x];any(u);u=drop(u)){int k=pc(P.r[low(u)]);w+=k==1?100:k==2?8:2;}
   int f=0;for(M u=o.b[x];any(u);u=drop(u)){int k=pc(P.b[low(u)]);if(k==2)f++;w+=k==2?7:3;}
   if(has(C,x))w+=2;cand[nc]=x;sc[nc++]=w;}
  for(int i=1;i<nc;i++){int c=cand[i],w=sc[i],j=i;for(;j>0&&sc[j-1]<w;j--){cand[j]=cand[j-1];sc[j]=sc[j-1];}cand[j]=c;sc[j]=w;}
  bool res=false;
  for(int i=0;i<nc&&!res;i++){int x=cand[i];Pos Q=P;takeB(Q,x);int y=-1;for(int j=0;j<Q.nb;j++)if(pc(Q.b[j])==1){y=low(Q.b[j]);break;}
   if(y>=0){takeA(Q,y);res=bob(Q);}
   else{if(n1&&x!=one){Pos R=Q;takeA(R,one);if(!bob(R))continue;}
    res=alice(Q);}
   if(over)return false;}
  put(h1,h2,res);return res;
 }
};
