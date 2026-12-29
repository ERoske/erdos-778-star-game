// Case C (Section 10.6): E8 is safe, and the side with two copies of w + E8 solved directly
#include "game.h"
#include "star.h"
#include <unordered_map>
static Star2 S(20,20);static int z,p,q,ne;static Pos base; // base: sets of w(S) without {z,i}
struct X{u64 A,B;};static unordered_map<u64,int> ms,mf;static long long ns=0;
static u64 k(X x,int t){return mix(x.A*3+t)^mix(x.B*7+99);}
static Pos at(X x){Pos P;P.rd=false;for(int j=0;j<base.nr;j++){u64 m=base.r[j].a;if(m&x.B)continue;m&=~x.A;if(!m){P.rd=true;continue;}P.red({m,0});}if(P.rd)P.nr=0;for(int j=0;j<base.nb;j++){u64 m=base.b[j].a;if(m&x.A)continue;m&=~x.B;if(!m){printf("blue set complete\n");exit(1);}P.blue({m,0});}return P;}
static bool win2(X x){return S.alice(at(x))==1;} // Alice to move, Bob second
static bool att(X x){Pos P=at(x);return any(S.mb.win1(P.b,P.nb));}
static bool blueDone(X x){for(int j=0;j<base.nb;j++)if((base.b[j].a&~x.B)==0)return true;return false;}
static bool F(X x){ // Alice has z, Bob to move and still has to take i: now, or after forcing moves
 auto it=mf.find(k(x,1));if(it!=mf.end())return it->second;bool r=att(x)||win2(x);
 if(!r)for(int e=0;e<ne&&!r;e++){if((x.A|x.B)>>e&1)continue;X y=x;y.B|=1ull<<e;if(blueDone(y)){r=true;break;}if(!att(y))continue;bool ok=true;for(int f=0;f<ne&&ok;f++){if((y.A|y.B)>>f&1)continue;X w=y;w.A|=1ull<<f;if(att(w))continue;if(!F(w))ok=false;}r=ok;}
 return mf[k(x,1)]=r;}
static bool safe(X x){auto it=ms.find(k(x,2));if(it!=ms.end())return it->second;ns++;bool r=true;u64 Z=1ull<<z;
 if(att(x))return ms[k(x,2)]=true;
 {X y=x;y.A|=Z;if(!F(y))r=false;}if(r){X y=x;y.B|=Z;if(!blueDone(y)&&!win2(y))r=false;}
 for(int e=0;e<ne&&r;e++){if(e==z||((x.A|x.B)>>e&1))continue;X y=x;y.A|=1ull<<e;if(att(y))continue;bool ok=false;
  {X w=y;w.B|=Z;if(blueDone(w)||win2(w))ok=true;}if(!ok&&win2(y))ok=true;
  for(int f=0;f<ne&&!ok;f++){if(f==z||((y.A|y.B)>>f&1))continue;X w=y;w.B|=1ull<<f;if(blueDone(w)||safe(w))ok=true;}
  if(!ok)r=false;}
 return ms[k(x,2)]=r;}
int main(int ac,char**av){loadParts();initSix();vector<string> ids;for(int i=1;i<ac;i++)ids.push_back(av[i]);if(ids.empty())ids.push_back("8,17");
 for(auto&id:ids){ms.clear();mf.clear();ns=0;Bld b;z=b.neu();p=b.neu();q=b.neu();b.P.red(mk3(z,p,q));b.P.blue(mk3(z,p,q));putPart(b,part(id),p,q,false,true,true);ne=b.ne;base=b.P;
  bool s=safe({0,0});printf("%s: %d edges, safe %d (positions %lld)\n",id.c_str(),ne,s,ns);}
 for(auto&id:ids){Bld b;int z1=b.neu(),z2=b.neu();b.P.red(bit(z1)|bit(z2));for(int t=0;t<2;t++){int zz=t?z2:z1;int pp=b.neu(),qq=b.neu();b.P.red(mk3(zz,pp,qq));b.P.blue(mk3(zz,pp,qq));putPart(b,part(t?string("8,17"):id),pp,qq,false,true,true);}
  printf("side a with w(%s) and w(8,17), %d edges, Alice first: ",id.c_str(),b.ne);fflush(stdout);printf("%s\n",S.alice(b.P)==1?"Bob":"ALICE");}}
