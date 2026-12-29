// second version of the star solver: same rules as Star, but node budgets per branch (small ones first) and a renamed (canonical-like) table key
#pragma once
#include "core.h"
struct Star2{ // 1 = Bob wins, 0 = Alice wins, -1 = budget used up
 struct E{u64 k1,k2;};
 MB mb;std::vector<E> T;u64 tm,nodes=0;
 Star2(int lgmb,int lg):mb(lgmb){T.assign(1ull<<lg,E{0,0});tm=(1ull<<lg)-1;}
 typedef Star::Occ Occ;
 void key(const Pos&P,u64 side,u64&h1,u64&h2){ // rename the elements by colour refinement; the key is the hash of the renamed position (so equal keys = isomorphic positions)
  int id[128],el[128],n=0;M all={0,0};int ns=P.nr+P.nb;for(int i=0;i<P.nr;i++)all=all|P.r[i];for(int i=0;i<P.nb;i++)all=all|P.b[i];
  for(M t=all;any(t);t=drop(t)){id[low(t)]=n;el[n++]=low(t);}
  static thread_local int s[2*MX][3];static thread_local int sk[2*MX];u64 c[128],d[128],sc[2*MX];
  for(int i=0;i<ns;i++){sk[i]=0;for(M t=i<P.nr?P.r[i]:P.b[i-P.nr];any(t);t=drop(t))s[i][sk[i]++]=id[low(t)];}
  for(int i=0;i<n;i++)c[i]=1;
  auto refine=[&](int rounds){for(int r=0;r<rounds;r++){for(int i=0;i<n;i++)d[i]=mix(c[i]+r);
    for(int i=0;i<ns;i++){u64 h=(i<P.nr?77:99)+sk[i]*1000;for(int k=0;k<sk[i];k++)h+=mix(c[s[i][k]]*3+5);h=mix(h);for(int k=0;k<sk[i];k++)d[s[i][k]]+=mix(h^0xABCDEF);}
    memcpy(c,d,n*sizeof(u64));}};
  refine(6);int ord[128];
  for(int step=0;;step++){for(int i=0;i<n;i++)ord[i]=i;std::sort(ord,ord+n,[&](int a,int b){return c[a]!=c[b]?c[a]<c[b]:a<b;});
   int t=-1,bl=1000;for(int i=0;i<n;){int j=i;while(j<n&&c[ord[j]]==c[ord[i]])j++;if(j-i>1&&j-i<bl){bl=j-i;t=ord[i];}i=j;}
   if(t<0)break;c[t]=mix(c[t]+0x5555+step);refine(4);}
  int nw[128];for(int i=0;i<n;i++)nw[ord[i]]=i;
  h1=side*0x55555;h2=side*0x77777+1;for(int i=0;i<ns;i++){M m={0,0};for(int k=0;k<sk[i];k++)m=m|bit(nw[s[i][k]]);hset(m,i<P.nr?101:202,h1,h2);}h1&=~1ull;}
 int look(u64 h1,u64 h2){E&e=T[(h1>>1)&tm];if((e.k1&~1ull)==h1&&e.k2==h2)return (int)(e.k1&1);return -1;}
 void put(u64 h1,u64 h2,int v){E&e=T[(h1>>1)&tm];e.k1=h1|(v?1:0);e.k2=h2;}
 static const int F0=8,FM=6;
 int alice(Pos P,double B=1e18){
  if(P.rd)return any(mb.win2(P.b,P.nb));
  Occ o;Star::reduce(P,o);if(!P.nr)return 1;
  std::vector<Pos> cs;Star::split(P,o,cs);
  int cnt=0;M C={0,0};
  for(size_t i=0;i<cs.size();i++)if(cs[i].nb){M c=mb.win1(cs[i].b,cs[i].nb);if(any(c)){cnt++;C=c;}}
  if(cnt>=2)return 1;
  if(cnt==0){bool unk=false;for(auto&c:cs){int r=alice1(c,B);if(r==0)return 0;if(r<0)unk=true;}return unk?-1:1;}
  u64 h1=0,h2=0;key(P,3,h1,h2);int v=look(h1,h2);if(v>=0)return v;if(B<1)return -1;nodes++;u64 st=nodes;
  std::vector<int> ys;M reg=C;
  while(any(reg)){int y=low(reg);reg=drop(reg);Pos Q=P;Star::takeA(Q,y);M r=mb.win1(Q.b,Q.nb);if(any(r)){reg=reg&r;M keep={0,0};for(int z:ys)if(has(r,z))keep=keep|bit(z);std::vector<int> y2;for(int z:ys)if(has(keep,z))y2.push_back(z);ys=y2;continue;}
   if(Q.rd){put(h1,h2,0);return 0;}ys.push_back(y);}
  return finish(P,ys,h1,h2,B,st);
 }
 int finish(const Pos&P,std::vector<int>&ys,u64 h1,u64 h2,double B,u64 st){ // all Alice moves ys must be won by Bob
  std::vector<int> cur=ys;
  for(double b=F0;;b*=FM){double bb=b<B?b:B;std::vector<int> nx;for(int y:cur){double lft=B-(double)(nodes-st);if(lft<1){return -1;}Pos Q=P;Star::takeA(Q,y);int r=bob(Q,bb<lft?bb:lft);if(r==0){put(h1,h2,0);return 0;}if(r<0)nx.push_back(y);}
   if(nx.empty()){put(h1,h2,1);return 1;}cur=nx;if(b>=B)return -1;}
 }
 int alice1(const Pos&P,double B=1e18){
  if(!P.nr)return 1;
  for(int i=0;i<P.nr;i++)if(pc(P.r[i])<=1)return 0;
  if(!any(mb.win1(P.r,P.nr)))return 1;
  u64 h1=0,h2=0;key(P,1,h1,h2);int v=look(h1,h2);if(v>=0)return v;if(B<1)return -1;nodes++;u64 st=nodes;
  Occ o;Star::occs(P,o);int cand[128],sc[128],nc=0;
  for(M t=o.all;any(t);t=drop(t)){int x=low(t);if(Star::domd(P,o,x))continue;int w=0;for(M u=o.r[x];any(u);u=drop(u))w+=pc(P.r[low(u)])==2?8:2;w+=pc(o.b[x]);cand[nc]=x;sc[nc++]=w;}
  for(int i=1;i<nc;i++){int c=cand[i],w=sc[i],j=i;for(;j>0&&sc[j-1]<w;j--){cand[j]=cand[j-1];sc[j]=sc[j-1];}cand[j]=c;sc[j]=w;}
  std::vector<int> ys(cand,cand+nc);return finish(P,ys,h1,h2,B,st);
 }
 int bob(Pos P,double B=1e18){
  if(any(mb.win1(P.b,P.nb)))return 1;
  if(P.rd)return 0;
  Occ o;Star::reduce(P,o);if(!P.nr)return 1;
  M C=mb.win1(P.r,P.nr);if(!any(C))return 1;
  {M reg=C,g[MX];while(any(reg)){int y=low(reg);int m=0;for(int i=0;i<P.nr;i++)if(!has(P.r[i],y))g[m++]=P.r[i];M r=mb.win1(g,m);if(!any(r))return 1;reg=reg&r;}}
  u64 h1=0,h2=0;key(P,2,h1,h2);int v=look(h1,h2);if(v>=0)return v;if(B<1)return -1;nodes++;u64 st=nodes;
  std::vector<Pos> cs;Star::split(P,o,cs);
  if(cs.size()>1){int lost=0,unk=0;bool l1=true;for(auto&c:cs){int r=alice1(c,B);if(r<0){unk++;}if(r==0){lost++;int q=bob(c,B);if(q==0){put(h1,h2,0);return 0;}if(q<0)l1=false;}}
   if(!unk&&(lost==0||(lost==1&&l1))){put(h1,h2,1);return 1;}
   if(unk||lost==1)return -1;} // lost==1 and that component open
  int one=-1;for(int i=0;i<P.nr;i++)if(pc(P.r[i])==1)one=low(P.r[i]);
  std::vector<std::pair<int,int>> cd;
  for(M t=o.all;any(t);t=drop(t)){int x=low(t);if(Star::domd(P,o,x))continue;int w=0;
   for(M u=o.r[x];any(u);u=drop(u)){int k=pc(P.r[low(u)]);w+=k==1?100:k==2?8:2;}
   for(M u=o.b[x];any(u);u=drop(u))w+=pc(P.b[low(u)])==2?7:3;
   if(has(C,x))w+=2;cd.push_back({-w,x});}
  std::sort(cd.begin(),cd.end());std::vector<int> cur;for(auto&p:cd)cur.push_back(p.second);
  for(double b=F0;;b*=FM){double bb=b<B?b:B;std::vector<int> nx;
   for(int x:cur){double lft=B-(double)(nodes-st);if(lft<1)return -1;double q=bb<lft?bb:lft;Pos Q=P;Star::takeB(Q,x);int y=-1;for(int j=0;j<Q.nb;j++)if(pc(Q.b[j])==1){y=low(Q.b[j]);break;}
    int r;if(y>=0){Star::takeA(Q,y);r=bob(Q,q);}
    else{if(one>=0&&x!=one){Pos R=Q;Star::takeA(R,one);if(!any(mb.win1(R.b,R.nb)))continue;}r=alice(Q,q);}
    if(r==1){put(h1,h2,1);return 1;}if(r<0)nx.push_back(x);}
   if(nx.empty()){put(h1,h2,0);return 0;}cur=nx;if(b>=B)return -1;}
 }
};
