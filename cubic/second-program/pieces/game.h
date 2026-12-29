#pragma once
#include "model.h"
struct Game{vector<int> o;bool operator<(const Game&g)const{return o<g.o;}}; // option per edge, -1 = plain
struct CertCore{int id=-1;long long states=-1;vector<Game> g;vector<Lab> left;int nleft=-1,ngames=-1;};
static u64 pcanon(){return 0;}
static bool readCert(const string&fn,int m,map<int,CertCore>&cc){ifstream f(fn);if(!f)return false;string l;CertCore*c=nullptr;while(getline(f,l)){if(l.empty()||l[0]=='#')continue;stringstream ss(l);string w;ss>>w;
  if(w=="core"){int N,id;ss>>N>>id;CertCore x;x.id=id;string k;while(ss>>k){long long v;ss>>v;if(k=="states")x.states=v;if(k=="games")x.ngames=(int)v;if(k=="left")x.nleft=(int)v;}if(cc.count(id)){printf("core %d twice\n",id);}cc[id]=x;c=&cc[id];}
  else if(w=="W"){Game g;g.o.assign(m,-1);string t;while(ss>>t){size_t p=t.find(':');int e=stoi(t.substr(0,p)),o=stoi(t.substr(p+1));if(e<1||e>=m||o<0||o>8||g.o[e]!=-1){printf("bad option in core %d: %s\n",c->id,l.c_str());exit(1);}g.o[e]=o;}c->g.push_back(g);}
  else if(w=="LEFT"){Lab b;ss>>hex>>b.D>>b.B>>b.H;c->left.push_back(b);}
  else{printf("unknown line %s\n",l.c_str());exit(1);}}
 return true;}
// covers: per label the set of edges where it is allowed
struct Cov{u64 P,D,B,H;};
static Cov cover(const Setup&s,const Game&g){Cov c{0,0,0,0};for(int e=1;e<(int)g.o.size();e++){int o=g.o[e];u64 b=1ull<<e;if(o==-1)c.P|=b;else if(o<=1){c.D|=b;c.H|=b;}else if(o<=5){c.D|=b;c.H|=b;c.B|=b;}else if(o<=7){c.P|=b;c.D|=b;}else c.D|=b;}return c;}
static bool covers(const Cov&c,const Lab&l,u64 all){return !(l.D&~c.D)&&!(l.B&~c.B)&&!(l.H&~c.H)&&!((all&~(l.D|l.B|l.H))&~c.P);}
// star-game board of a recorded game. fill(e,L0,L1) may put something else on edge e
static void gameBoard(const Setup&s,const Game&g,Bld&b){const Core&c=*s.c;int m=(int)c.e.size();vector<array<int,3>> at(c.n);vector<int> k(c.n,0);vector<array<int,2>> L(m);
 auto put=[&](int v,int x){at[v][k[v]++]=x;};
 for(int i=1;i<m;i++){int L0=b.neu(),L1=L0;int o=g.o[i];if(o>=0&&o!=6&&o!=7)L1=b.neu();L[i]={L0,L1};put(c.e[i].first,L0);put(c.e[i].second,L1);}
 int y1=-1;
 if(s.caseB)for(int v=0;v<c.n;v++)if(v==s.y){y1=b.neu();} // private edge of the extra red set at y
 for(int v=0;v<c.n;v++){if(v==s.a||v==s.b){if(k[v]!=2){printf("degree\n");exit(1);}b.P.red(bit(at[v][0])|bit(at[v][1]));}
  else if(v==s.y){b.P.blue(bit(at[v][0])|bit(at[v][1]));b.P.red(mk3(at[v][0],at[v][1],y1));}
  else{M x=mk3(at[v][0],at[v][1],at[v][2]);b.P.red(x);b.P.blue(x);}}
 auto claw=[&](int e,int end){int v=end?c.e[e].second:c.e[e].first;if(v==s.a||v==s.b||v==s.y)return;int me=L[e][end];M x={0,0};for(int j=0;j<3;j++)if(at[v][j]!=me)x=x|bit(at[v][j]);if(pc(x)!=2){printf("claw\n");exit(1);}b.P.red(x|bit(b.neu()));};
 for(int e=1;e<m;e++){int o=g.o[e];if(o<0)continue;if(o==6||o==7){claw(e,o-6);continue;}int A=L[e][0],B=L[e][1];if(o==8){putPart(b,*dia,A,B,false,true,true);continue;}
  if(o&1)swap(A,B);int i=b.neu(),j=b.neu();b.P.red(bit(A)|bit(i));b.P.blue(mk3(B,i,j));if(o==2||o==3)b.P.red(mk3(A,B,b.neu()));if(o==4||o==5)b.P.red(mk3(A,B,j));if(o>=2){claw(e,0);claw(e,1);}}
}
static string show(const Game&g){string s;for(int e=0;e<(int)g.o.size();e++)if(g.o[e]>=0)s+=" "+to_string(e)+":"+to_string(g.o[e]);return s;}
static string show(const Lab&l){char t[80];sprintf(t,"D %llx B %llx H %llx",l.D,l.B,l.H);return t;}
