// Sections and lemmas are those of Star-game-cubic-graphs.pdf (Version 2). In the comments uW is the part U, F0 the list F, F0' the list F' and 19 hanging parts that cannot occur there.
// The star games of Case A2 (A: Bob moves first, Z on one edge) and Case B1 (B: the board B(C), Bob moves second, Z on one edge or on none).   games threads hard outfile listA listB
#include "game.h"
#include "star.h"
#include <thread>
#include <atomic>
#include <mutex>
#include <chrono>
struct J{bool cb;int N,id,e;int res=-1,o=-1;double t=0;u64 nodes=0;};
int main(int ac,char**av){int th=atoi(av[1]),hard=atoi(av[2]);FILE*fo=fopen(av[3],"w");loadParts();initSix();vector<J> js;
 for(int k=4;k<ac;k++){string f=av[k];bool cb=f.find('B')!=string::npos;ifstream in(f);int a,b,c;while(in>>a>>b>>c){if(!cb&&c==0)continue;J j;j.cb=cb;j.N=a;j.id=b;j.e=c;js.push_back(j);}}
 stable_sort(js.begin(),js.end(),[](const J&a,const J&b){return a.N<b.N;});map<int,vector<Core>> all;for(int N=4;N<=30;N+=2){cores.clear();loadCores(N);all[N]=cores;}
 int lo=0,hi=(int)js.size()-1;mutex mx;auto T0=chrono::steady_clock::now();
 auto w=[&](int me){Star2 S(19,21);for(;;){int k;{lock_guard<mutex> g(mx);if(lo>hi)break;k=me<hard?hi--:lo++;}J&j=js[k];auto t0=chrono::steady_clock::now();S.nodes=0;
   const Core&c=all[j.N][j.cb?j.id/2:j.id];Setup s=mk(c,j.cb,j.id%2);int m=3*j.N/2;vector<Bld> bs;for(int o=0;o<(j.e?2:1);o++){Game g;g.o.assign(m,-1);if(j.e)g.o[j.e]=o;Bld b;gameBoard(s,g,b);bs.push_back(b);}
   vector<int> r(bs.size(),-1);bool done=false;for(double B=3000;!done;B*=8){bool unk=false;for(size_t i=0;i<bs.size()&&!done;i++){if(r[i]==0)continue;r[i]=j.cb?S.alice(bs[i].P,B):S.bob(bs[i].P,B);if(r[i]==1){done=true;j.o=(int)i;j.res=1;}if(r[i]<0)unk=true;}if(!unk&&!done){j.res=0;done=true;}}
   j.t=chrono::duration<double>(chrono::steady_clock::now()-t0).count();j.nodes=S.nodes;lock_guard<mutex> g(mx);
   fprintf(fo,"%c %d %d %d orient %d %s %.1f s %llu nodes\n",j.cb?'B':'A',j.N,j.id,j.e,j.o,j.res?"BOB":"NOT WON",j.t,j.nodes);fflush(fo);if(!j.res){printf("%c N=%d id %d edge %d: NOT WON\n",j.cb?'B':'A',j.N,j.id,j.e);fflush(stdout);}}};
 vector<thread> t;for(int i=0;i<th;i++)t.emplace_back(w,i);for(auto&x:t)x.join();
 map<pair<bool,pair<int,bool>>,array<int,2>> h;for(auto&j:js)h[{j.cb,{j.N,j.e!=0}}][j.res]++;for(auto&x:h)printf("%c N=%2d %s: won %d, not won %d\n",x.first.first?'B':'A',x.first.second.first,x.first.second.second?"Z on one edge":"alone        ",x.second[1],x.second[0]);
 int won=0;double tt=0;for(auto&j:js){won+=j.res;tt+=j.t;}printf("games %d, won by Bob %d; %.0f thread-seconds, %.0f s\n",(int)js.size(),won,tt,chrono::duration<double>(chrono::steady_clock::now()-T0).count());fclose(fo);}
