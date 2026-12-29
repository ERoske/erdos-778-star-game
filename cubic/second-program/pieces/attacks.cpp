// Sections and lemmas are those of Star-game-cubic-graphs.pdf (Version 2). In the comments uW is the part U, F0 the list F, F0' the list F' and 19 hanging parts that cannot occur there.
// Case A2 (mode A) and Case B1 (mode B), attack tests: uW on no edge, one edge, two edges.   attacks A|B threads allpairsUpToN outfile
#include "game.h"
#include <thread>
#include <atomic>
#include <mutex>
int main(int ac,char**av){bool cb=av[1][0]=='B';int th=atoi(av[2]),ap=atoi(av[3]);FILE*fo=fopen(av[4],"w");loadParts();initSix();long long T0=0,T1=0,T2=0,base=0,one=0,two=0,cor=0;
 for(int N=4;N<=30;N+=2){cores.clear();loadCores(N);int m=3*N/2,total=(int)cores.size()*(cb?2:1);atomic<int> nx{0};mutex mx;long long b0=0,b1=0,b2=0,t1=0,t2=0;vector<string> out(total);
  auto w=[&](){MB mb(17);for(;;){int i=nx++;if(i>=total)break;Setup s=cb?mk(cores[i/2],true,i%2):mk(cores[i],false,0);
    auto na=[&](u64 H){vector<int> ch;return noAttack(mb,s,Lab{0,0,H},ch);};
    bool z=na(0);vector<int> no;long long p1=0,p2=0,bad2=0;string o;if(z)o+=to_string(N)+" "+to_string(i)+" 0\n";
    for(int e=1;e<m;e++){p1++;if(na(1ull<<e)){no.push_back(e);o+=to_string(N)+" "+to_string(i)+" "+to_string(e)+"\n";}}
    for(int e=1;e<m;e++)for(int f=e+1;f<m;f++){bool both=find(no.begin(),no.end(),e)!=no.end()&&find(no.begin(),no.end(),f)!=no.end();if(!both&&N>ap)continue;p2++;if(na(1ull<<e|1ull<<f)){bad2++;printf("%c N=%d id %d: no attack with uW on edges %d and %d\n",av[1][0],N,i,e,f);}}
    if(!z&&!no.empty())printf("%c N=%d id %d: attack alone, but none with uW on an edge\n",av[1][0],N,i);
    out[i]=o;lock_guard<mutex> g(mx);b0+=z;b1+=no.size();b2+=bad2;t1+=p1;t2+=p2;}};
  vector<thread> t;for(int i=0;i<th;i++)t.emplace_back(w);for(auto&x:t)x.join();for(auto&o:out)fputs(o.c_str(),fo);fflush(fo);
  printf("%c N=%2d: boards %5d; without attack: alone %5lld, uW on one edge %4lld (of %lld), uW on two edges %lld (tested %lld)\n",av[1][0],N,total,b0,b1,t1,b2,t2);fflush(stdout);
  cor+=total;base+=b0;one+=b1;two+=b2;T1+=t1;T2+=t2;}
 printf("%c all: boards %lld; without attack: alone %lld, one edge %lld of %lld, two edges %lld of %lld\n",av[1][0],cor,base,one,T1,two,T2);fclose(fo);}
