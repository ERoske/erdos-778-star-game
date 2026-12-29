# same_parts.py: compares two lists of parts up to isomorphism.   python same_parts.py ../../parts.txt parts.txt
import sys, collections
def code(n,u,v,E):
    nb=[[] for _ in range(n)]
    for a,b in E: nb[a].append(b); nb[b].append(a)
    if u==v: starts=[(u,nb[u][0])]
    else: starts=[(u,v),(v,u)]
    nb[u].append(v); nb[v].append(u)
    best=[None]
    def go(pos,cnt,lab,order,cur):
        if best[0] is not None and tuple(cur)>best[0][:len(cur)]: return
        if pos==n:
            t=tuple(cur)
            if best[0] is None or t<best[0]: best[0]=t
            return
        x=order[pos]; known=sorted(lab[y] for y in nb[x] if y in lab); fresh=[]
        for y in nb[x]:
            if y not in lab and y not in fresh: fresh.append(y)
        row=known+[cnt+i for i in range(len(fresh))]
        for perm in ([fresh] if len(fresh)<2 else [fresh,fresh[::-1]]):
            l2=dict(lab); o2=list(order)
            for i,y in enumerate(perm): l2[y]=cnt+i; o2.append(y)
            go(pos+1,cnt+len(fresh),l2,o2,cur+row)
    for a,b in starts: go(0,2,{a:0,b:1},[a,b],[])
    return (n,u==v,best[0])
old={}
for l in open(sys.argv[2]):
    if l[0]=="#": continue
    f=[x.strip() for x in l.split(";")]; u,v=map(int,f[2].split()); E=[tuple(map(int,e.split("-"))) for e in f[3].split()]
    old[code(int(f[1]),u,v,E)]=(f[0],f[4],u,v,E)
new={}
for l in open(sys.argv[1]):
    f=[x.strip() for x in l.split(";")]; u,v=map(int,f[1].split()); E=[tuple(map(int,e.split("-"))) for e in f[2].split()]
    new[code(int(f[0]),u,v,E)]=1
print(len(old),len(new),"missing in new:",len(set(old)-set(new)),"extra in new:",len(set(new)-set(old)))
miss=sorted(set(old)-set(new),key=lambda k:k[0]); print(collections.Counter(k[0] for k in miss))
for k in miss[:4]: print(old[k])
