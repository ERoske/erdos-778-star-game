// Sections and lemmas are those of Star-game-cubic-graphs.pdf (Version 2). In the comments uW is the part U, F0 the list F, F0' the list F' and 19 hanging parts that cannot occur there.
// Lemma 9 (e) and the small boards of Cases A3, B1 and B2, and tests with real parts.   small mode threads [maxn]
// mode 9: K(S), S in F0'; mode 1: Case A3, Case B1 with three parallel edges, Case B2 with E8; mode 3: A3 with two real parts; mode 5: B(C) of Case B1 (three parallel edges) with real parts; mode 6: Case C, sides with two real parts; mode 7: B(C) of Case B2 with real parts
#include "game.h"
#include "star.h"
#include <thread>
#include <atomic>
#include <mutex>
#include <chrono>
struct Job{string n;Pos P;int ne;bool alice;int res=-1;double t=0;u64 nodes=0;};
static void Z(Bld&b,int A,int B){int i=b.neu(),j=b.neu();b.P.red(bit(A)|bit(i));b.P.blue(mk3(B,i,j));}
int main(int ac,char**av){int mode=atoi(av[1]),th=atoi(av[2]),maxn=ac>3?atoi(av[3]):99;loadParts();initSix();vector<Job> J;auto add=[&](const string&n,const Bld&b,bool al){Job j;j.n=n;j.P=b.P;j.ne=b.ne;j.alice=al;J.push_back(j);};
 vector<const Part*> F0,F0p;{ifstream f("f0.txt"),g("f0p.txt");string t;while(f>>t)F0.push_back(&part(t));while(g>>t)F0p.push_back(&part(t));}
 auto K=[&](Bld&b,const Part&p){int x=b.neu(),y=b.neu();b.P.red(bit(x)|bit(y));putPart(b,p,x,y,false,true,true);};
 auto wS=[&](Bld&b,const Part&p,int z){int x=b.neu(),y=b.neu();b.P.red(mk3(z,x,y));b.P.blue(mk3(z,x,y));putPart(b,p,x,y,false,true,true);};
 if(mode==9){for(auto p:F0p)if(p->n<=maxn){Bld b;K(b,*p);add("K("+p->id+")",b,true);}{Bld b;K(b,part("8,17"));add("K(8,17) Bob first",b,false);}{Bld b;K(b,part("8,17"));K(b,part("8,17"));add("2 x K(8,17) Bob first",b,false);add("2 x K(8,17) Alice first (not claimed)",b,true);}}
 if(mode==1){for(int o=0;o<4;o++){Bld b;int p1=b.neu(),q1=b.neu(),p2=b.neu(),q2=b.neu();b.P.red(bit(p1)|bit(p2));b.P.red(bit(q1)|bit(q2));Z(b,o&1?q1:p1,o&1?p1:q1);Z(b,o&2?q2:p2,o&2?p2:q2);add("A3 Z+Z, L0 at "+string(o&1?"b":"a")+(o&2?"b":"a")+", Bob first",b,false);}
  for(int o=0;o<2;o++){Bld b;int e=b.neu(),p=b.neu(),q=b.neu(),x=b.neu();b.P.red(bit(e)|bit(p));b.P.blue(bit(e)|bit(q));b.P.red(mk3(e,q,x));Z(b,o?q:p,o?p:q);add(string("B1 edge+Z, L0 at ")+(o?"y":"b"),b,true);}
  for(int o=0;o<4;o++){Bld b;int p1=b.neu(),q1=b.neu(),p2=b.neu(),q2=b.neu(),x=b.neu();b.P.red(bit(p1)|bit(p2));b.P.blue(bit(q1)|bit(q2));b.P.red(mk3(q1,q2,x));Z(b,o&1?q1:p1,o&1?p1:q1);Z(b,o&2?q2:p2,o&2?p2:q2);add("B1 Z+Z, L0 at "+string(o&1?"y":"b")+(o&2?"y":"b"),b,true);}
  {Bld b;int z=b.neu(),i=b.neu();b.P.red(bit(z)|bit(i));wS(b,part("8,17"),z);add("B2 with E8, "+to_string(b.ne)+" edges",b,true);}}
 vector<const Part*> G=F0;G.push_back(dia);
 if(mode==3)for(size_t i=0;i<G.size();i++)for(size_t j=i;j<G.size();j++)for(int r=0;r<2;r++){if(G[i]->n+G[j]->n>maxn)continue;Bld b;int p1=b.neu(),q1=b.neu(),p2=b.neu(),q2=b.neu();b.P.red(bit(p1)|bit(p2));b.P.red(bit(q1)|bit(q2));putPart(b,*G[i],p1,q1,false,true,true);putPart(b,*G[j],p2,q2,r!=0,true,true);add("A3 "+G[i]->id+" + "+G[j]->id+(r?"r":""),b,false);}
 if(mode==5)for(int i=-1;i<(int)G.size();i++)for(int j=max(i,0);j<(int)G.size();j++)for(int r=0;r<4;r++){if((i<0?0:G[i]->n)+G[j]->n>maxn||(i<0&&(r&1)))continue;if(i>=0&&(G[i]==dia||G[j]==dia))continue;Bld b;int p1=b.neu(),q1=i<0?p1:b.neu(),p2=b.neu(),q2=b.neu(),x=b.neu();b.P.red(bit(p1)|bit(p2));b.P.blue(bit(q1)|bit(q2));b.P.red(mk3(q1,q2,x));if(i>=0)putPart(b,*G[i],p1,q1,(r&1)!=0,true,true);putPart(b,*G[j],p2,q2,(r&2)!=0,true,true);add("B1 "+(i<0?string("edge"):G[i]->id)+(r&1?"r":"")+" + "+G[j]->id+(r&2?"r":""),b,true);}
 if(mode==6)for(size_t i=0;i<F0p.size();i++)for(size_t j=i;j<F0p.size();j++){if(F0p[i]->n+F0p[j]->n>maxn)continue;Bld b;int z=b.neu(),i2=b.neu();b.P.red(bit(z)|bit(i2));wS(b,*F0p[i],z);wS(b,*F0p[j],i2);add("C-ii "+F0p[i]->id+" + "+F0p[j]->id,b,true);}
 if(mode==7)for(auto p:F0p)if(p->n<=maxn){Bld b;int z=b.neu(),i=b.neu();b.P.red(bit(z)|bit(i));wS(b,*p,z);add("B2 w("+p->id+")",b,true);}
 vector<int> ord(J.size());for(size_t i=0;i<J.size();i++)ord[i]=(int)i;stable_sort(ord.begin(),ord.end(),[&](int a,int b){return J[a].ne<J[b].ne;});atomic<int> nx{0};mutex mx;
 auto w=[&](){Star2 S(19,20);for(;;){int k=nx++;if(k>=(int)J.size())break;Job&j=J[ord[k]];auto t0=chrono::steady_clock::now();S.nodes=0;j.res=j.alice?S.alice(j.P):S.bob(j.P);j.nodes=S.nodes;j.t=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
   if(j.res!=1||j.t>60||mode==1||j.n.find("8,17)")!=string::npos){lock_guard<mutex> g(mx);printf("%s: %s (%.1f s, %llu nodes)\n",j.n.c_str(),j.res==1?"Bob":"ALICE",j.t,j.nodes);fflush(stdout);}}};
 vector<thread> t;for(int i=0;i<th;i++)t.emplace_back(w);for(auto&x:t)x.join();int c[2]={0,0};double tt=0,mxt=0;for(auto&j:J){c[j.res==1]++;tt+=j.t;mxt=max(mxt,j.t);}printf("mode %d, max %d: boards %d, Bob wins %d, Alice %d; %.0f thread-seconds, longest %.1f\n",mode,maxn,(int)J.size(),c[1],c[0],tt,mxt);}
