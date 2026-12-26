# (1) pairing strategy on 4-regular graphs, every line of play by outcome; (2) exact minimax for 1-, 2- and small 4-regular graphs
import itertools, networkx as nx, random, time
from functools import lru_cache
t0=time.time(); random.seed(7)
def out_pairs(G):
    own={v:[] for v in G}
    for c in nx.connected_components(G):
        for a,b in nx.eulerian_circuit(G.subgraph(c)): own[a].append((a,b))
    P=list(own.values()); assert all(len(p)==2 for p in P) and sum(map(len,P))==G.number_of_edges()
    assert len({frozenset(e) for p in P for e in p})==G.number_of_edges(); return P
def test_pair(G):
    P=out_pairs(G); idx={v:i for i,v in enumerate(G)}; bad=0
    for choice in itertools.product((0,1),repeat=len(P)):      # every possible final board when Bob answers inside pairs
        r=[0]*len(idx)
        for p,c in zip(P,choice):
            a,b=p[c]; r[idx[a]]+=1; r[idx[b]]+=1
        bad+= max(r)>4-min(r)                                  # Alice wins iff max red > max blue
    return bad,2**len(P)
g=o=b=0
for n in range(5,14):
    for s in range(6 if n<12 else 2):
        G=nx.random_regular_graph(4,n,seed=100*n+s); x,y=test_pair(G); g+=1;o+=y;b+=x
D=nx.disjoint_union(nx.complete_graph(5),nx.complete_graph(5)); x,y=test_pair(D); g+=1;o+=y;b+=x
print("4-regular pairing:",g,"graphs,",o,"final boards, Alice wins:",b)
def alice_wins(G):
    E=[tuple(e) for e in nx.convert_node_labels_to_integers(G).edges()]; n=G.number_of_nodes(); m=len(E); full=(1<<m)-1
    @lru_cache(None)
    def f(R,B):
        free=full&~(R|B)
        if not free:
            r=[0]*n;bl=[0]*n
            for i,(a,c) in enumerate(E):
                q=r if R>>i&1 else bl; q[a]+=1;q[c]+=1
            return max(r)>max(bl)
        al=bin(R).count("1")==bin(B).count("1"); L=[i for i in range(m) if free>>i&1]
        return any(f(R|1<<i,B) for i in L) if al else all(f(R,B|1<<i) for i in L)
    return f(0,0)
def parts(n,k=3):
    if n==0: yield []
    for a in range(k,n+1):
        for r in parts(n-a,a): yield [a]+r
print("2-regular, exact, Alice wins on:",[p for n in range(3,11) for p in parts(n) if alice_wins(nx.disjoint_union_all([nx.cycle_graph(a) for a in p]))])
print("1-regular, exact, Alice wins on k copies of K2, k =",[k for k in range(1,7) if alice_wins(nx.disjoint_union_all([nx.path_graph(2)]*k))])
print("K5 exact Alice wins:",alice_wins(nx.complete_graph(5)),"| %.0fs"%(time.time()-t0))
