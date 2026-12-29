# F0 = the list F of the text, F0' = the list F' and 19 hanging parts that cannot occur there, from parts.txt. A diamond is removable if its two outer neighbours are different and not adjacent.
import collections
P=[]
for l in open('parts.txt'):
    if l[0]=='#' or not l.strip(): continue
    s=[x.strip() for x in l.split(';')]
    n=int(s[1]);u,v=map(int,s[2].split());E=[tuple(map(int,e.split('-'))) for e in s[3].split()]
    P.append((s[0],n,u,v,E))
def removable(n,u,v,E,same):
    # same=False: outer neighbours A=n (at u), B=n+1 (at v), different, not adjacent. same=True: both = n
    A=n;B=n if same else n+1
    adj=collections.defaultdict(list)
    for x,y in E: adj[x].append(y);adj[y].append(x)
    adj[u].append(A);adj[A].append(u);adj[v].append(B);adj[B].append(v)
    assert all(len(adj[i])==3 for i in range(n))
    r=[]
    for q in range(n):
        for t in adj[q]:
            if t<=q or t>=n: continue
            c=[x for x in adj[q] if x!=t]          # q,t the middle vertices: same two other neighbours p,s, not adjacent
            if sorted(c)!=sorted(x for x in adj[t] if x!=q): continue
            p,s=c
            if p>=n or s>=n or p==s or s in adj[p]: continue
            x=[w for w in adj[p] if w not in(q,t)][0];y=[w for w in adj[s] if w not in(q,t)][0]
            if x!=y and y not in adj[x]: r.append((p,q,t,s))
    return r
if __name__=='__main__':
    F0=[p for p in P if not removable(*p[1:],False)];F1=[p for p in P if not removable(*p[1:],True)]
    print('parts',len(P),'F0',len(F0),'hanging',sum(p[2]==p[3] for p in F0),'sizes',sorted(collections.Counter(p[1] for p in F0).items()))
    print("F0'",len(F1),'hanging',sum(p[2]==p[3] for p in F1),'sizes',sorted(collections.Counter(p[1] for p in F1).items()))
    a={p[0] for p in F0};b={p[0] for p in F1};print('F0 subset of F0\':',a<=b,'; only in F0\':',' '.join(p[0] for p in F1 if p[0] not in a))
    print('E8 in F0, F0\':','8,17' in a,'8,17' in b)
    open('f0.txt','w').write('\n'.join(p[0] for p in F0)+'\n');open('f0p.txt','w').write('\n'.join(p[0] for p in F1)+'\n');open('hang.txt','w').write('\n'.join(p[0] for p in P if p[2]==p[3])+'\n')
