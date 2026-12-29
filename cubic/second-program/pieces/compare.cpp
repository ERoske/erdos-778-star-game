// Sections and lemmas are those of Star-game-cubic-graphs.pdf (Version 2). In the comments uW is the part U, F0 the list F, F0' the list F' and 19 hanging parts that cannot occur there.
// Lemma 9 (b), (c), (d): its own finite test X -> Y with red and blue sets, for both players to move.
// compare what(7 = (b), a = (c), b = (d)) threads limit(million) files or parts...
#include "game.h"
#include "star.h"
#include <unordered_map>
#include <thread>
#include <atomic>
#include <mutex>
#include <chrono>
typedef u64 U;static inline int ctz(U x){return low(M{x,0});}static inline int pcu(U x){return pc(M{x,0});}
struct Sd{U r[20],b[20];int nr=0,nb=0;};struct St{Sd x,y;int ox[2],oy[2];bool rx=false,ry=false;};
struct Cmp{MB mb;int K;unordered_map<U,char> memo;U cnt=0,limit=0;bool over=false;Cmp(int k):mb(17),K(k){}
 static int sup(U*s,int n){for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&(s[j]&~s[i])==0&&(s[i]!=s[j]||j<i)){s[i]=s[--n];i--;break;}return n;}
 bool att(const Sd&x){M m[20];for(int i=0;i<x.nb;i++)m[i]=M{x.b[i],0};return x.nb&&any(mb.win1(m,x.nb));}
 bool att2(const Sd&x){M m[20];for(int i=0;i<x.nb;i++)m[i]=M{x.b[i],0};return x.nb&&any(mb.win2(m,x.nb));}
 // colour e; result: a set of that colour is complete
 static bool col(Sd&s,int e,int c){U q=1ull<<e;bool full=false;int m=0;for(int i=0;i<s.nr;i++){U t=s.r[i];if(t&q){if(c==2)continue;t&=~q;if(!t)full=true;}s.r[m++]=t;}s.nr=m;bool f2=false;m=0;for(int i=0;i<s.nb;i++){U t=s.b[i];if(t&q){if(c==1)continue;t&=~q;if(!t)f2=true;}s.b[m++]=t;}s.nb=m;return c==1?full:f2;}
 void occ(const Sd&s,U*o,U&all)const{all=0;for(int i=0;i<s.nr;i++)all|=s.r[i];for(int i=0;i<s.nb;i++)all|=s.b[i];for(U t=all;t;t&=t-1)o[ctz(t)]=0;for(int i=0;i<s.nr;i++)for(U t=s.r[i];t;t&=t-1)o[ctz(t)]|=1ull<<i;for(int i=0;i<s.nb;i++)for(U t=s.b[i];t;t&=t-1)o[ctz(t)]|=1ull<<(20+i);for(int k=0;k<K;k++)if(all>>k&1)o[k]|=1ull<<(50+k);}
 void norm(St&s)const{if(s.ry||s.rx)s.x.nr=0;if(s.ry)s.rx=false;Sd&x=s.x;x.nr=sup(x.r,x.nr);x.nb=sup(x.b,x.nb);for(;;){U o[64],all;occ(x,o,all);U d=0;for(U t=all;t&&!d;t&=t-1){int a=ctz(t);for(U u=t&(t-1);u;u&=u-1){int b=ctz(u);if(o[a]==o[b]){d=o[a];break;}}}if(!d)return;int m=0;for(int i=0;i<x.nr;i++)if(!(d>>i&1))x.r[m++]=x.r[i];int mm=0;for(int i=0;i<x.nb;i++)if(!(d>>(20+i)&1))x.b[mm++]=x.b[i];x.nr=m;x.nb=mm;}}
 // useful free edges of X: outer ones, and private ones that no other private one dominates; best first
 int cand(const St&s,int*c,bool outerAll)const{U o[64],all;occ(s.x,o,all);int n=0;int w[64];for(int k=0;k<K;k++)if(!s.ox[k]&&((all>>k&1)||outerAll)){c[n]=k;w[n++]=0;}U pr=all&~((1ull<<K)-1);for(U t=pr;t;t&=t-1){int a=ctz(t);bool dom=false;for(U u=pr;u&&!dom;u&=u-1){int b=ctz(u);if(b!=a&&(o[a]&~o[b])==0&&(o[a]!=o[b]||b<a))dom=true;}if(!dom){c[n]=a;w[n++]=0;}}
  for(int i=0;i<n;i++){U q=1ull<<c[i];for(int j=0;j<s.x.nr;j++)if(s.x.r[j]&q){int z=pcu(s.x.r[j]);w[i]+=z==1?100:z==2?6:2;}for(int j=0;j<s.x.nb;j++)if(s.x.b[j]&q){int z=pcu(s.x.b[j]);w[i]+=z==1?100:z==2?5:2;}}
  for(int i=1;i<n;i++)for(int j=i;j&&w[j]>w[j-1];j--){swap(w[j],w[j-1]);swap(c[j],c[j-1]);}return n;}
 U key(const St&s,int mode)const{ // private edges of X renamed in the order of a refined colour, ties by number: equal keys mean equal positions up to renaming
  const Sd&x=s.x;int n=x.nr+x.nb;U sets[40];for(int i=0;i<x.nr;i++)sets[i]=x.r[i];for(int i=0;i<x.nb;i++)sets[x.nr+i]=x.b[i];U all=0;for(int i=0;i<n;i++)all|=sets[i];U h[64],sh[40];for(U t=all;t;t&=t-1){int e=ctz(t);h[e]=e<K?mix(e+100):7;}
  for(int rd=0;rd<4;rd++){for(int i=0;i<n;i++){U q=0;for(U t=sets[i];t;t&=t-1)q+=mix(h[ctz(t)]);sh[i]=mix(q*2+(i<x.nr)+17*pcu(sets[i]));}U g[64];for(U t=all;t;t&=t-1)g[ctz(t)]=h[ctz(t)]*3;for(int i=0;i<n;i++)for(U t=sets[i];t;t&=t-1)g[ctz(t)]+=sh[i];for(U t=all;t;t&=t-1)h[ctz(t)]=mix(g[ctz(t)]);}
  int id[64],m=0;for(U t=all&~((1ull<<K)-1);t;t&=t-1){int e=ctz(t),j=m++;while(j&&h[id[j-1]]>h[e]){id[j]=id[j-1];j--;}id[j]=e;}int nm[64];for(int k=0;k<K;k++)nm[k]=k;for(int i=0;i<m;i++)nm[id[i]]=K+i;
  U hh=0;for(int i=0;i<n;i++){U q=0;for(U t=sets[i];t;t&=t-1)q|=1ull<<nm[ctz(t)];hh+=i<x.nr?mix(q*2+0x9e3779b97f4a7c15ull):mix((q*2+1)^0x5851f42d4c957f2dull);}
  U a=mix(mode*77+1),g=0;for(int i=0;i<s.y.nr;i++)g+=mix(s.y.r[i]*4+2+(1ull<<40));for(int i=0;i<s.y.nb;i++)g+=mix(s.y.b[i]*4+3+(1ull<<41));return mix(hh^mix(g+a+s.ox[0]+3*s.ox[1]+9*s.oy[0]+27*s.oy[1]+81*s.rx+162*s.ry));}
 bool bx=false; // set by X(): blue set complete in reality
 St X(const St&s,int e,int c){St t=s;bool f=col(t.x,e,c);if(e<K)t.ox[e]=c;bx=f&&c==2;if(f&&c==1)t.rx=true;if(!bx)norm(t);return t;}
 // picture move; false if it completes a blue set of Y
 bool Y(St&t,int e,int c){bool f=col(t.y,e,c);if(e<K)t.oy[e]=c;if(f&&c==2)return false;if(f)t.ry=true;t.y.nr=sup(t.y.r,t.y.nr);if(t.ry)t.y.nr=0;norm(t);return true;}
 int fy(const St&s,int*f)const{U all=0;for(int i=0;i<s.y.nr;i++)all|=s.y.r[i];for(int i=0;i<s.y.nb;i++)all|=s.y.b[i];int n=0;for(int k=0;k<K;k++)if(!s.oy[k])f[n++]=k;for(U t=all&~((1ull<<K)-1);t;t&=t-1)f[n++]=ctz(t);return n;}
 bool find(U k,bool&r){auto it=memo.find(k);if(it==memo.end())return false;r=it->second!=0;return true;}
 bool A(const St&s){if(over)return false;if(s.y.nb==0&&(s.ry||(!s.rx&&s.x.nr==0)))return true;if(att2(s.x))return true;if(s.rx&&!s.ry&&s.y.nr==0)return false;U k=key(s,1);bool r;if(find(k,r))return r;if(++cnt>limit){over=true;return false;}r=true;
  int c[64],n=cand(s,c,true);for(int i=0;i<n&&r;i++){int a=c[i];St t=X(s,a,1);if(att(t.x))continue;if(a<K&&s.oy[a]==0){Y(t,a,1);r=B(t);}else r=R(t);}
  int f[8],m=r?fy(s,f):0;for(int i=0;i<m&&r;i++)r=V(s,f[i]);if(!over)memo[k]=r;return r;}
 bool exch(const St&s,int f,bool reply){int c[64],n=cand(s,c,false);for(int i=0;i<n;i++){St u=X(s,c[i],2);if(bx)return true;if(!att(u.x))continue;bool ok=true;U all=0;for(int j=0;j<u.x.nb;j++)all|=u.x.b[j];for(U t=all;t&&ok;t&=t-1){int e=ctz(t);St w=X(u,e,1);if(att(w.x))continue;if(e<K&&s.oy[e]==0){ok=false;break;}ok=reply?R(w):V(w,f);}if(ok)return true;if(over)return false;}return false;}
 bool R(const St&s){ // Bob answers in X (picture: Alice to move), or lets Alice pass or move in the picture
  if(over)return false;if(att(s.x))return true;U k=key(s,2);bool r;if(find(k,r))return r;r=false;U sg=0;for(int i=0;i<s.x.nr;i++)if(pcu(s.x.r[i])==1)sg|=s.x.r[i];int c[64],n=cand(s,c,false);
  r=exch(s,0,true);if(!r&&!over){if(sg){if(!(sg&(sg-1))){St t=X(s,ctz(sg),2);r=bx||A(t);}}else{if(!n)r=A(s);for(int i=0;i<n&&!r;i++){St t=X(s,c[i],2);r=bx||A(t);}}}
  if(!r){int f[8],m=fy(s,f);for(int i=0;i<m&&!r;i++){St t=s;Y(t,f[i],1);if(sg&&!t.ry)continue;r=B(t);}if(!r&&!sg)r=B(s);}
  if(!over)memo[k]=r;return r;}
 bool B(const St&s){if(over)return false;if(!V(s,-1))return false;int f[8],m=fy(s,f);for(int i=0;i<m;i++)if(!V(s,f[i]))return false;return true;}
 bool V(const St&s,int f){if(over)return false;if(att(s.x))return true;U k=key(s,20+f);bool r;if(find(k,r))return r;r=false;if(f<0)r=A(s);else{St t=s;if(Y(t,f,2)){if(f<K&&s.ox[f]==0){t=X(t,f,2);r=bx||A(t);}else r=R(t);}}if(!r)r=exch(s,f,false);if(!over)memo[k]=r;return r;}
};
static void addS(Sd&d,const Part&p,int L0,int L1,int first,bool rev){vector<U> v(p.n,0);int ne=first;for(auto&e:p.e){U q=1ull<<ne++;v[e.first]|=q;v[e.second]|=q;}v[p.u]|=1ull<<(rev?L1:L0);v[p.v]|=1ull<<(rev?L0:L1);for(U t:v){d.r[d.nr++]=t;d.b[d.nb++]=t;}}
int main(int ac,char**av){char what=av[1][0];int th=atoi(av[2]);double lim=atof(av[3])*1e6;loadParts();initSix();vector<string> ids;for(int i=4;i<ac;i++){ifstream in(av[i]);if(in){string t;while(in>>t)ids.push_back(t);}else ids.push_back(av[i]);}stable_sort(ids.begin(),ids.end(),[](const string&a,const string&b){return part(a).n<part(b).n;});
 atomic<int> nx{0};mutex mx;vector<int> res(ids.size(),0);auto T0=chrono::steady_clock::now();
 auto w=[&](){for(;;){int k=nx++;if(k>=(int)ids.size())break;auto t0=chrono::steady_clock::now();const Part&p=part(ids[k]);int r=1;U n=0;string bad;for(int rev=0;rev<2&&r==1;rev++){Cmp t(what=='b'?1:2);t.limit=(U)lim;St s;s.ox[0]=s.ox[1]=s.oy[0]=s.oy[1]=0;
    if(what=='7'){addS(s.x,p,0,1,2,rev);s.y.r[s.y.nr++]=1|4;s.y.b[s.y.nb++]=2|4|8;}
    if(what=='a'){addS(s.x,p,2,3,4,rev);s.x.r[s.x.nr++]=7;s.x.b[s.x.nb++]=7;Cmp::col(s.x,3,2);s.y.b[s.y.nb++]=3;s.y.r[s.y.nr++]=3|4;}
    if(what=='b'){s.ox[1]=s.oy[1]=1;addS(s.x,p,2,3,4,rev);s.x.r[s.x.nr++]=1|4;Cmp::col(s.x,3,2);s.y.r[s.y.nr++]=1|4;}
    t.norm(s);bool a=t.A(s),b=a&&t.B(s);r=t.over?2:(a&&b);n+=t.cnt;if(r!=1)bad=string(rev?"reversed ":"")+(a?"Bob to move":"Alice to move");}
   res[k]=r;double tm=chrono::duration<double>(chrono::steady_clock::now()-t0).count();lock_guard<mutex> g(mx);if(r!=1||tm>30){printf("%c %s: %s %s (%llu steps, %.1f s)\n",what,ids[k].c_str(),r==1?"yes":r==2?"limit":"NO",bad.c_str(),n,tm);fflush(stdout);}}};
 vector<thread> t;for(int i=0;i<th;i++)t.emplace_back(w);for(auto&x:t)x.join();int c[3]={0,0,0};for(int r:res)c[r]++;printf("test %c: %d parts, yes (both ways, both players) %d, no %d, limit %d; %.0f s\n",what,(int)ids.size(),c[1],c[0],c[2],chrono::duration<double>(chrono::steady_clock::now()-T0).count());}
