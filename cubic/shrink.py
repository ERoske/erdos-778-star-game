# Independent check of the case analysis: every connected cubic graph G (not 3-connected, not a ring of diamonds) from a file has one of the
# reductions used in the proof, and the result G' is a simple connected cubic graph with >= 10 dots that is no ring of diamonds.
# usage: python shrink.py FILE N [N ...]     (N = 16 or more; FILE as written by "cubic_cuts all NMAX THREADS FILE"; needs networkx)
# Graphs in FILE that are 3-connected are skipped.
import sys, collections
import networkx as nx
sys.stdout.reconfigure(encoding='utf-8')
def read(fn, want):
    for line in open(fn):
        x=list(map(int,line.split())); n=x[0]
        if n!=want: continue
        G=nx.Graph(); 
        for v in range(n):
            for i in range(3): G.add_edge(v,x[1+3*v+i])
        yield G
def small_cut(G):                          # is there a cut of one or two lines?
    if next(nx.bridges(G),None): return True
    for e in list(G.edges):
        G.remove_edge(*e); b=next(nx.bridges(G),None); G.add_edge(*e)
        if b: return True
    return False
def ring(G):
    k=sum(1 for u,v in G.edges if len(set(G[u])&set(G[v]))==2)
    return 4*k==len(G)
def cubic_simple(M):                       # M: MultiGraph
    return all(d==3 for _,d in M.degree) and nx.number_of_selfloops(M)==0 and all(M.number_of_edges(u,v)==1 for u,v in M.edges())
def smooth(G, removed):                    # delete the dots, then smooth all dots of degree 2; None if something is left that is no subdivision of a cubic graph
    M=nx.MultiGraph(G); M.remove_nodes_from(removed)
    if any(d<2 for _,d in M.degree): return None
    for v in [v for v,d in M.degree if d==2]:
        nb=[w for w in M[v] for _ in range(M.number_of_edges(v,w))]
        if len(nb)!=2 or v in nb: return None
        M.remove_node(v); M.add_edge(nb[0],nb[1])
    return M
def ok(M):
    if M is None or len(M)<10 or not cubic_simple(M): return False
    H=nx.Graph(M); return nx.is_connected(H) and not ring(H)
def triangles(G): return {frozenset((u,v,w)) for u,v in G.edges for w in set(G[u])&set(G[v])}
def diamonds(G):
    r=[]
    for u,v in G.edges:
        c=set(G[u])&set(G[v])
        if len(c)==2:
            a,d=sorted(c)
            if not G.has_edge(a,d): r.append((a,u,v,d))
    return r
def third(G,v,known): 
    s=[w for w in G[v] if w not in known]; assert len(s)==1; return s[0]
def step(G):
    """follows the proof literally; returns the name of the case"""
    n=len(G); D=diamonds(G); inD={frozenset(t) for a,b,c,d in D for t in ((a,b,c),(b,c,d))}
    rem=[]                                # removable diamonds
    for a,b,c,d in D:
        p=third(G,a,(b,c)); q=third(G,d,(b,c))
        if p!=q and not G.has_edge(p,q): rem.append((a,b,c,d,p,q))
    for T in triangles(G):
        if T not in inD:
            q=list(T); out=[third(G,x,T) for x in q]; assert len(set(out))==3
            M=nx.MultiGraph(G); M.remove_nodes_from(T); M.add_edges_from(('y',o) for o in out)
            if ok(M): return '2 contract triangle'
            assert ring(nx.Graph(M))
            assert any(ok(smooth(G,[c])) for a,b,c,d,p,q in rem); return '2 ring: remove a diamond'
    if rem:
        good=[ok(smooth(G,[x[2]])) for x in rem]
        assert any(good); return '3 remove a diamond'+('' if all(good) else ' (another one)')
    br=list(nx.bridges(G))
    if br:
        for r1,r2 in br:
            H=G.copy(); H.remove_edge(r1,r2); A=nx.node_connected_component(H,r1)
            for r,S in ((r1,A),(r2,set(G)-A)):
                M=smooth(G,[v for v in G if v not in S])
                assert M is not None and cubic_simple(M),'side not simple'
                if len(M)>=10: assert ok(M); return '4 side of a bridge'
        return '4 SMALL SIDES'
    def goodv(v):
        if any(v in t or any(w in t for w in G[v]) for t in triangles(G)): return False
        N=list(G[v]); return all(set(G[N[i]])!=set(G[N[j]]) for i in range(3) for j in range(i))
    if D:
        a,b,c,d=D[0]; p=third(G,a,(b,c)); q=third(G,d,(b,c)); assert G.has_edge(p,q)
        p1=third(G,p,(a,q)); q1=third(G,q,(d,p)); assert p1!=q1
        if not G.has_edge(p1,q1): assert ok(smooth(G,[a,b,c,d])); return '5a cut out six dots'
        if n<=12: return '5a small'
        assert goodv(p1); M=smooth(G,[p1]); assert ok(M) and any(True for _ in nx.bridges(nx.Graph(M))); return '5a good dot'
    # no triangles: every cut of two lines, every end
    E=list(G.edges); res=set()
    for i in range(len(E)):
        H=G.copy(); H.remove_edge(*E[i])
        for f in nx.bridges(H):
            K=H.copy(); K.remove_edge(*f); A=nx.node_connected_component(K,E[i][0])
            for a1,a2 in (E[i],E[i][::-1]):
                S=A if a1 in A else set(G)-A
                if goodv(a1): M=smooth(G,[a1]); assert ok(M) and any(True for _ in nx.bridges(nx.Graph(M))); res.add('5b good end'); continue
                x,y=[w for w in G[a1] if w!=a2]; assert set(G[x])==set(G[y]); w1,w2=[w for w in G[x] if w!=a1]
                z1=third(G,w1,(x,y)); z2=third(G,w2,(x,y)); assert a2 not in (z1,z2)
                if z1!=z2: assert ok(smooth(G,[x])); res.add('5b K23'); continue
                z=z1; zz=third(G,z,(w1,w2)); assert zz!=a2
                if not G.has_edge(a2,zz): assert ok(smooth(G,[y,w2])); res.add('5b K33'); continue
                assert goodv(a2); M=smooth(G,[a2]); assert ok(M); res.add('5b K33 with a rung')
    assert res; return '+'.join(sorted(res))
if __name__=='__main__':
    fn=sys.argv[1]
    for n in map(int,sys.argv[2:]):
        c=collections.Counter(); r=0
        for G in read(fn,n):
            if not small_cut(G): continue
            if ring(G): r+=1; continue
            c[step(G)]+=1
        print('n =',n,'rings',r,'others',sum(c.values()))
        for k,v in c.most_common(): print('   %6d  %s'%(v,k))
        sys.stdout.flush()
