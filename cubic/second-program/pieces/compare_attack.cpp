// Sections and lemmas are those of Star-game-cubic-graphs.pdf (Version 2). In the comments uW is the part U, F0 the list F, F0' the list F' and 19 hanging parts that cannot occur there.
// Lemma 9 (a) and Lemma 8: the comparison S >= uW for an attack, by its own finite test. Only blue sets count, Bob = Maker.
// State: living blue sets of X (reality) and of Y (picture), colours of the two outer edges in both. Elements 0,1 = outer edges.
#include "game.h"
#include "star.h"
#include <unordered_map>
#include <thread>
#include <atomic>
#include <mutex>
#include <chrono>
struct F{int n;M s[24];};
struct St{F x,y;int ox[2],oy[2];}; // 0 free, 1 red, 2 blue
struct T6{MB mb;unordered_map<u64,char> memo;u64 cnt=0,limit=0;bool over=false;T6():mb(16){}
 // equivalent simplifications: 2-sets inside 3-sets, sets with two elements that occur in exactly the same sets (outer edges never count as private)
 static void occ(const F&f,M*o,M&all){all={0,0};for(int i=0;i<f.n;i++)all=all|f.s[i];for(M t=all;any(t);t=drop(t))o[low(t)]={0,0};for(int i=0;i<f.n;i++)for(M t=f.s[i];any(t);t=drop(t)){int x=low(t);o[x]=o[x]|bit(i);}for(int k=0;k<2;k++)if(has(all,k))o[k]=o[k]|bit(100+k);}
 static void red(F&f){f.n=Star::sup(f.s,f.n);M o[128],all;for(;;){occ(f,o,all);M d={0,0};for(int i=0;i<f.n;i++){int e[3],k=0;for(M t=f.s[i];any(t);t=drop(t))e[k++]=low(t);for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)if(o[e[a]]==o[e[b]])d=d|o[e[a]];}
   if(!any(d))return;int m=0;for(int i=0;i<f.n;i++)if(!has(d,i))f.s[m++]=f.s[i];f.n=m;}}
 static F take(const F&f,int e,bool blue){F g;g.n=0;M b=bit(e);for(int i=0;i<f.n;i++){if(!any(f.s[i]&b))g.s[g.n++]=f.s[i];else if(blue)g.s[g.n++]=f.s[i]&~b;}return g;}
 static bool full(const F&f){for(int i=0;i<f.n;i++)if(!any(f.s[i]))return true;return false;}
 // non-dominated free elements; outer edges that are free are always listed
 static vector<int> cand(const F&f,const int*o2){M o[128],all;occ(f,o,all);vector<int> r;for(int k=0;k<2;k++)if(!o2[k])r.push_back(k);for(M t=all;any(t);t=drop(t)){int x=low(t);if(x<2)continue;bool dom=false;for(M u=f.s[low(o[x])];any(u);u=drop(u)){int z=low(u);if(z!=x&&!any(o[x]&~o[z])){dom=true;break;}}if(!dom)r.push_back(x);}return r;}
 bool att(const F&f){return any(mb.win1(f.s,f.n));}
 bool att2(const F&f){return any(mb.win2(f.s,f.n));}
 static u64 hs(const St&s,int mode){u64 a=mode*1000003,b=0;for(int i=0;i<s.x.n;i++)hset(s.x.s[i],1,a,b);for(int i=0;i<s.y.n;i++)hset(s.y.s[i],2,a,b);return mix(a^mix(b+s.ox[0]+3*s.ox[1]+9*s.oy[0]+27*s.oy[1]));}
 static int look1(const vector<int>&v){return v.empty()?-1:v[0];}
 St xr(const St&s,int e,bool blue){St t=s;t.x=take(s.x,e,blue);if(e<2)t.ox[e]=blue?2:1;if(!full(t.x))red(t.x);return t;}
 St yr(const St&s,int e,bool blue){St t=s;t.y=take(s.y,e,blue);if(e<2)t.oy[e]=blue?2:1;if(!full(t.y))red(t.y);return t;}
 // Bob answers inside X with one more blue edge, picture unchanged, then Alice to move
 bool answer(const St&s){vector<int> c=cand(s.x,s.ox);if(c.empty())return A(s);vector<pair<int,int>> o;for(int e:c){St t=xr(s,e,true);if(full(t.x)||att2(t.x))return true;int w=att(t.x)?100:0;w+=e<2?(s.oy[e]==0?3:0):5;o.push_back({-w,e});}
  sort(o.begin(),o.end());for(auto&p:o)if(A(xr(s,p.second,true)))return true;return false;}
 bool imag(const St&s){vector<int> c=cand(s.y,s.oy);if(c.empty())return B(s);for(int k:c)if(B(yr(s,k,false)))return true;return false;} // a red edge of Alice in the picture only
 bool A(const St&s){ // Alice to move in both
  if(over)return false;if(att2(s.x))return true;u64 h=hs(s,1);auto it=memo.find(h);if(it!=memo.end())return it->second;if(++cnt>limit){over=true;return false;}
  bool r=true;for(int a:cand(s.x,s.ox)){St t=xr(s,a,false);if(att(t.x))continue;bool ok;if(a<2&&s.oy[a]==0)ok=B(yr(t,a,false));else ok=answer(t)||imag(t);if(!ok){r=false;break;}}
  if(r)for(int f:cand(s.y,s.oy))if(!V(s,f)){r=false;break;}
  if(!over)memo[h]=r;return r;}
 bool B(const St&s){if(over)return false;if(att(s.x))return true;u64 h=hs(s,2);auto it=memo.find(h);if(it!=memo.end())return it->second;bool r=true;for(int f:cand(s.y,s.oy))if(!V(s,f)){r=false;break;}if(r)r=A(s);if(!over)memo[h]=r;return r;}
 bool V(const St&s,int f){ // Bob to move, his strategy names f in Y
  if(over)return false;if(att(s.x))return true;u64 h=hs(s,10+f);auto it=memo.find(h);if(it!=memo.end())return it->second;if(++cnt>limit){over=true;return false;}bool r=false;
  St t=yr(s,f,true);if(!full(t.y)){if(f<2){if(s.ox[f]==0)r=A(xr(t,f,true));else if(s.ox[f]==2)r=answer(t);}else r=answer(t)||imag(t);}
  if(!r)for(int e:cand(s.x,s.ox)){St u=xr(s,e,true);if(full(u.x)||!att(u.x))continue;bool ok=true; // exchange
    // answers of Alice: every free edge of X; only edges in living sets can stop the threat
    M all={0,0};for(int i=0;i<u.x.n;i++)all=all|u.x.s[i];for(M q=all;any(q)&&ok;q=drop(q)){int c=low(q);St w=xr(u,c,false);if(att(w.x))continue;if(c<2&&s.oy[c]==0){ok=false;break;}if(!V(w,f))ok=false;}
    if(ok){r=true;break;}}
  if(!over)memo[h]=r;return r;}
};
static F fam(const Part&p,bool rev){Bld b;b.neu();b.neu();putPart(b,p,0,1,rev,false,true);F f;f.n=0;for(int i=0;i<b.P.nb;i++)f.s[f.n++]=b.P.b[i];return f;}
int main(int ac,char**av){int th=atoi(av[1]);double lim=atof(av[2]);string target=av[3];loadParts();initSix();vector<string> ids;for(int i=4;i<ac;i++){ifstream in(av[i]);if(in){string t;while(in>>t)ids.push_back(t);}else ids.push_back(av[i]);}
 atomic<int> nx{0};mutex mx;vector<int> res(ids.size(),0);
 auto w=[&](){for(;;){int k=nx++;if(k>=(int)ids.size())break;auto t0=chrono::steady_clock::now();const Part&p=part(ids[k]);int r=1;u64 n=0;for(int rev=0;rev<2&&r==1;rev++){T6 t;t.limit=(u64)lim;St s;s.x=fam(p,rev!=0);s.y=fam(part(target),false);s.ox[0]=s.ox[1]=s.oy[0]=s.oy[1]=0;T6::red(s.x);T6::red(s.y);bool a=t.A(s),b=a&&t.B(s);r=t.over?2:(a&&b);n+=t.cnt;}
   res[k]=r;double tm=chrono::duration<double>(chrono::steady_clock::now()-t0).count();lock_guard<mutex> g(mx);if(r!=1||tm>20){printf("%s: %s (%llu steps, %.1f s)\n",ids[k].c_str(),r==1?"yes":r==2?"limit":"NO",n,tm);fflush(stdout);}}};
 vector<thread> t;for(int i=0;i<th;i++)t.emplace_back(w);for(auto&x:t)x.join();int c[3]={0,0,0};for(int r:res)c[r]++;printf(">= %s: %d parts, yes both ways %d, no %d, limit %d\n",target.c_str(),(int)ids.size(),c[1],c[0],c[2]);}
