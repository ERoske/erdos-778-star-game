// cores, parts, labels, boards (written from the text of the proof only)
#pragma once
#include "core.h"
#include <set>
#include <deque>
#include <map>
#include <array>
#include <functional>
#include <fstream>
#include <sstream>
#include <iostream>
using namespace std;
struct Part{string id;int n,u,v;vector<pair<int,int>> e;bool fr;};
struct Core{int n;vector<array<int,3>> nb;vector<pair<int,int>> e;};
struct Piece{int k;vector<pair<int,int>> e;vector<int> out;int a;bool diff;}; // a=-1: R3
static vector<Part> parts;static vector<Core> cores;static vector<Piece> r3,r5;
static vector<string> splits(const string&s,char c){vector<string> r;string t;stringstream ss(s);while(getline(ss,t,c))r.push_back(t);return r;}
static vector<pair<int,int>> edges(const string&s){vector<pair<int,int>> r;stringstream ss(s);string t;while(ss>>t){size_t p=t.find('-');r.push_back({atoi(t.substr(0,p).c_str()),atoi(t.substr(p+1).c_str())});}return r;}
static void loadParts(){ifstream f("parts.txt");string l;while(getline(f,l)){if(l.empty()||l[0]=='#')continue;auto s=splits(l,';');Part p;stringstream(s[0])>>p.id;p.n=stoi(s[1]);stringstream(s[2])>>p.u>>p.v;p.e=edges(s[3]);p.fr=s[4].find("free")!=string::npos;
  vector<int> d(p.n,0);for(auto&x:p.e){d[x.first]++;d[x.second]++;}d[p.u]++;d[p.v]++;for(int x:d)if(x!=3){printf("part %s not cubic\n",p.id.c_str());exit(1);}parts.push_back(p);}}
static const Part& part(const string&id){for(auto&p:parts)if(p.id==id)return p;printf("no part %s\n",id.c_str());exit(1);}
static void loadPieces(){ifstream f("reducible.txt");string l;int sec=0;while(getline(f,l)){if(l.empty())continue;if(l[0]=='#'){sec++;continue;}auto s=splits(l,';');Piece p;p.k=stoi(s[0]);p.e=edges(s[1]);p.a=-1;
  if(sec==1){int x;stringstream ss(s[2]);while(ss>>x)p.out.push_back(x);p.diff=stoi(s[3])!=0;if(p.out.size()==3)r3.push_back(p);}
  else{p.a=stoi(s[2]);int x;stringstream ss(s[3]);while(ss>>x)p.out.push_back(x);p.diff=true;r5.push_back(p);}}}
static void loadCores(int N){ifstream f("fail.txt");string l;while(getline(f,l)){stringstream ss(l);int n;ss>>n;if(n!=N)continue;Core c;c.n=n;c.nb.resize(n);for(int i=0;i<n;i++)for(int j=0;j<3;j++)ss>>c.nb[i][j];
  for(int v=0;v<n;v++)for(int w:c.nb[v])if(w>v)c.e.push_back({v,w});if((int)c.e.size()!=3*n/2||c.e[0]!=make_pair(0,c.nb[0][0])){printf("core\n");exit(1);}cores.push_back(c);}}
struct Occ2{u64 in;vector<int> out;bool r5;bool diff;}; // out: the outer edges (for R5 without edge 0)
static void occurrences(const Core&c,int a,int b,int y,vector<Occ2>&res){ // a,b as in the case; y=-1 in case A. R3 avoids a,b,y; R5 contains a (or b), outer edge = edge 0
 auto eid=[&](int u,int v){if(u>v)swap(u,v);for(size_t i=0;i<c.e.size();i++)if(c.e[i].first==u&&c.e[i].second==v)return (int)i;return -1;};
 set<pair<u64,vector<int>>> seen;
 auto run=[&](const Piece&p,int root,int rootv,bool isr5,int avoid1,int avoid2){
  vector<int> ord{root};vector<char> in(p.k,0);in[root]=1;while((int)ord.size()<p.k){for(auto&x:p.e){if(in[x.first]&&!in[x.second]){in[x.second]=1;ord.push_back(x.second);break;}if(in[x.second]&&!in[x.first]){in[x.first]=1;ord.push_back(x.first);break;}}}
  vector<int> mp(p.k,-1);vector<char> used(c.n,0);
  function<void(int)> rec=[&](int i){
   if(i==p.k){u64 m=0;for(auto&x:p.e)m|=1ull<<eid(mp[x.first],mp[x.second]);vector<int> out;
    for(int v=0;v<p.k;v++)for(int w:c.nb[mp[v]]){int e=eid(mp[v],w);if(m>>e&1)continue;if(used[w]){return;}out.push_back(e);}
    sort(out.begin(),out.end());if(isr5){if(out.empty()||out[0]!=0)return;out.erase(out.begin());}
    if((int)out.size()!=(isr5?2:3))return;if(seen.insert({m,out}).second)res.push_back({m,out,isr5,p.diff});return;}
   int q=ord[i];for(int v=0;v<c.n;v++){if(used[v]||v==avoid1||v==avoid2)continue;bool ok=true;for(auto&x:p.e){int o=x.first==q?x.second:x.second==q?x.first:-1;if(o>=0&&mp[o]>=0&&eid(mp[o],v)<0){ok=false;break;}}
    if(!ok)continue;mp[q]=v;used[v]=1;rec(i+1);used[v]=0;mp[q]=-1;}};
  if(rootv>=0){mp[root]=rootv;used[rootv]=1;rec(1);}
  else for(int v=0;v<c.n;v++){if(v==avoid1||v==avoid2)continue;mp[root]=v;used[v]=1;rec(1);used[v]=0;mp[root]=-1;}};
 if(y<0){for(auto&p:r3)run(p,0,-1,false,a,b);for(auto&p:r5){run(p,p.a,a,true,b,b);run(p,p.a,b,true,a,a);}}
 else{for(auto&p:r3)run(p,0,-1,false,b,y);for(auto&p:r5)run(p,p.a,b,true,y,y);}
}
// labels: 0 plain 1 D 2 B 3 H
struct Lab{u64 D,B,H;bool operator<(const Lab&o)const{return tie(D,B,H)<tie(o.D,o.B,o.H);}bool operator==(const Lab&o)const{return D==o.D&&B==o.B&&H==o.H;}};
struct Setup{const Core*c;int a,b,y;bool caseB;u64 atA,atY;vector<Occ2> occ;}; // caseB: b, y; a unused
static Setup mk(const Core&c,bool caseB,int side){Setup s;s.c=&c;s.caseB=caseB;int x=c.nb[0][0];
 if(!caseB){s.a=0;s.b=x;s.y=-1;}else{s.a=-1;s.b=side?x:0;s.y=side?0:x;}
 s.atA=s.atY=0;for(size_t i=1;i<c.e.size();i++){int u=c.e[i].first,v=c.e[i].second;if(u==s.a||v==s.a||u==s.b||v==s.b)s.atA|=1ull<<i;if(u==s.y||v==s.y)s.atY|=1ull<<i;}
 occurrences(c,s.a,s.b,s.y,s.occ);return s;}
struct Bld{int ne=0;Pos P;int neu(){if(ne>=128){printf("too many elements\n");exit(1);}return ne++;}};
static M mk3(int x,int y,int z){return bit(x)|bit(y)|bit(z);}
// put a part between L0 (at its u, or at v if rev) and L1; adds the sets of its vertices
static void putPart(Bld&b,const Part&p,int L0,int L1,bool rev,bool red,bool blue){vector<M> s(p.n,M{0,0});for(auto&x:p.e){int e=b.neu();s[x.first]=s[x.first]|bit(e);s[x.second]=s[x.second]|bit(e);}
 int u=rev?p.v:p.u,v=rev?p.u:p.v;s[u]=s[u]|bit(L0);s[v]=s[v]|bit(L1);for(auto&m:s){if(pc(m)!=3){printf("part set\n");exit(1);}if(red)b.P.red(m);if(blue)b.P.blue(m);}}
static vector<pair<const Part*,bool>> six;static const Part*uW,*dia;
static bool symPart(const Part&p){vector<int> q(p.n);for(int i=0;i<p.n;i++)q[i]=i;set<pair<int,int>> E;for(auto&x:p.e){E.insert(x);E.insert({x.second,x.first});}
 do{if(q[p.u]!=p.v||q[p.v]!=p.u)continue;bool ok=true;for(auto&x:p.e)if(!E.count({q[x.first],q[x.second]})){ok=false;break;}if(ok)return true;}while(next_permutation(q.begin(),q.end()));return false;}
static void initSix(){dia=&part("4,0");for(auto&p:parts)if(p.n==6){if(p.u==p.v)uW=&p;else{six.push_back({&p,false});if(!symPart(p))six.push_back({&p,true});}}}
// blue board of a labelled core. ch: choice for each B edge in order
typedef function<bool(Bld&,int e,int L0,int L1)> Sub; 
static void blueBoard(const Setup&s,const Lab&l,const vector<int>&ch,Bld&b,const Sub*sub=nullptr){
 const Core&c=*s.c;int m=(int)c.e.size();vector<M> vs(c.n,M{0,0});int k=0;
 for(int i=1;i<m;i++){int L0=b.neu(),L1=L0;bool d=l.D>>i&1,bb=l.B>>i&1,h=l.H>>i&1;if(d||bb||h)L1=b.neu();
  vs[c.e[i].first]=vs[c.e[i].first]|bit(L0);vs[c.e[i].second]=vs[c.e[i].second]|bit(L1);
  if(sub&&(d||bb||h)&&(*sub)(b,i,L0,L1))continue;
  if(d)putPart(b,*dia,L0,L1,false,false,true);if(h)putPart(b,*uW,L0,L1,false,false,true);if(bb){auto&q=six[ch[k++]];putPart(b,*q.first,L0,L1,q.second,false,true);}}
 for(int v=0;v<c.n;v++){if(v==s.b||v==s.a)continue;M x=vs[v];if(v==s.y)x=x|bit(b.neu());if(pc(x)!=3){printf("vertex set\n");exit(1);}b.P.blue(x);}
}
// true if there is a choice of 6-vertex parts without an attack; ch = that choice (start value = first guess)
static bool noAttack(MB&mb,const Setup&s,const Lab&l,vector<int>&ch){int k=(int)__popcnt64(l.B);vector<int> g=ch;g.resize(k,0);
 {Bld b;blueBoard(s,l,g,b);if(!any(mb.win1(b.P.b,b.P.nb))){ch=g;return true;}}
 if(!k)return false;vector<int> x(k,0);
 for(;;){if(x!=g){Bld b;blueBoard(s,l,x,b);if(!any(mb.win1(b.P.b,b.P.nb))){ch=x;return true;}}
  int i=0;for(;i<k;i++){if(++x[i]<(int)six.size())break;x[i]=0;}if(i==k)return false;}}
static bool reducible(const Setup&s,const Lab&l){u64 any_=l.D|l.B|l.H;for(auto&o:s.occ){if(o.in&any_)continue;if(!o.diff)return true;
  // ends of the outer edges: vertex of M, or a private vertex if the edge has a label
  vector<int> en;for(int e:o.out){if(any_>>e&1){en.push_back(1000+e);continue;}int u=s.c->e[e].first,v=s.c->e[e].second;bool uin=false;for(size_t i=0;i<s.c->e.size();i++)if((o.in>>i&1)&&(s.c->e[i].first==u||s.c->e[i].second==u))uin=true;en.push_back(uin?v:u);}
  if(o.r5&&!s.caseB){ // third end: the other end of ab
   bool ain=false;for(size_t i=0;i<s.c->e.size();i++)if((o.in>>i&1)&&(s.c->e[i].first==s.a||s.c->e[i].second==s.a))ain=true;en.push_back(ain?s.b:s.a);}
  if(o.r5&&s.caseB)en.push_back(2000);
  sort(en.begin(),en.end());if(unique(en.begin(),en.end())==en.end())return true;}
 return false;}
static bool distinctInM(const Setup&s,const Occ2&o){Setup t=s;t.occ={o};return reducible(t,Lab{0,0,0});}
// all labelled cores that need a game
struct Lister{MB&mb;const Setup&s;vector<Lab> out;long long tests=0;vector<Occ2> firm;size_t maxOut=0;
 Lister(MB&m,const Setup&st):mb(m),s(st){for(auto&o:st.occ)if(distinctInM(st,o))firm.push_back(o);}
 void run(){vector<int> ch;Lab l{0,0,0};tests++;if(!noAttack(mb,s,l,ch))return;rec(l,ch,1);}
 vector<int> allow(int e){if((s.atA|s.atY)>>e&1)return {2,3};return {1,2,3};}
 void rec(const Lab&l,const vector<int>&ch,u64 dec){ // dec: decided edges
  u64 lab=l.D|l.B|l.H;const Occ2*best=nullptr;int bn=99;
  for(auto&o:firm)if(!(o.in&lab)){int k=(int)__popcnt64(o.in&~dec);if(k<bn){bn=k;best=&o;}}
  if(best){if(bn==0)return;u64 d=dec;for(int e=1;e<(int)s.c->e.size();e++)if((best->in&~dec)>>e&1){for(int t:allow(e))add(l,ch,d|1ull<<e,e,t);d|=1ull<<e;}return;}
  // all firm pieces are broken: this labelling (rest plain) is a leaf, then more labels in increasing edge order
  bool small=!s.caseB&&!l.B&&!l.H&&s.c->n+4*(int)__popcnt64(l.D)<=18;
  if(!small&&!reducible(s,l)){out.push_back(l);if(maxOut&&out.size()>maxOut){printf("list too long\n");exit(1);}}
  u64 d=dec;for(int e=1;e<(int)s.c->e.size();e++)if(!(d>>e&1)){for(int t:allow(e))add(l,ch,d|1ull<<e,e,t);d|=1ull<<e;}
 }
 void add(Lab l,const vector<int>&ch,u64 dec,int e,int t){u64 b=1ull<<e;vector<int> c2=ch;
  if(t==1)l.D|=b;if(t==3)l.H|=b;if(t==2){int pos=(int)__popcnt64(l.B&(b-1));l.B|=b;c2.insert(c2.begin()+pos,0);}
  tests++;if(!noAttack(mb,s,l,c2))return;rec(l,c2,dec);}
};
