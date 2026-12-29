# diamond_hand.py: the strategy in the proof of Lemma 7 (Section 9 of Star-game-cubic-graphs.pdf, Version 2), typed in line by line and followed against every play of Alice.
# step 'x' = Bob takes x;  '!x' = Alice's forced answer x (checked: otherwise Bob completes a blue claw);  'E' = Alice takes e in the picture.
import sys
D=['m','l','a1','a2','c','b1','b2']; SETS={'p':('m','a1','a2'),'q':('a1','c','b1'),'r':('a2','c','b2'),'s':('b1','b2','l')}
S1={'m':'l','l':'m','a1':'b1','b1':'a1','a2':'b2','b2':'a2','c':'c'}; S2={'m':'m','l':'l','a1':'a2','a2':'a1','b1':'b2','b2':'b1','c':'c'}; ID={x:x for x in D}; S12={x:S1[S2[x]] for x in D}
PAIRS=lambda *p:{'pairs':[tuple(x.split('/')) for x in p]}
END=PAIRS()
# ---- the text ----
P1={'sym':[S2],'m':('c',PAIRS('a1/a2','b1/b2')),
    'a1':('b1',{'m':('a2',END),'c':('a2',END),'b2':('a2',END),'a2':('m',PAIRS('c/b2'))}),
    'c':('b1',{'a2':('b2',PAIRS('m/a1')),'b2':('a2',END),'m':('a2',END),'a1':('a2',END)}),
    'b1':('b2',{'a1':('c !a2 m',END),'c':('a1',END),'m':('a1',END),'a2':('a1',END)})}
P2={'sym':[S1,S2,S12],'m':('a1',{'a2':('b2',END),'b1':('b2',END),'l':('b2',END),'b2':('a2',PAIRS('b1/l'))}),
    'a1':('b1',{'a2':('b2 !l m',END),'m':('a2',END),'l':('a2',END),'b2':('a2',END)})}
LISE={'pairs':[],'l_is_e':True}                      # m is blue, the four vertices are dead, l is e
P4={'name':('l',END),'l':('E',PAIRS('b1/b2')),'b1':('b2',LISE),'b2':('b1',LISE)}
P3={'name':('b2 !a2 l !b1 m',END),'l':('E',PAIRS('m/a2','b1/b2')),
    'm':('a2 !b2 E',PAIRS('b1/l')),'b2':('E',PAIRS('m/a2','b1/l')),'b1':('b2 !a2 m',LISE),'a2':('m',P4)}
START={'sym':[S1,S2,S12],'l':('E',P1),'c':('E',P2),'a1':('c',P3)}
AFTER_C={'a1':'b2 !a2 l !b1 m','b1':'a2 !b2 m !a1 l','l':'a1 !b1 a2 WIN:b2,m','else':'b1 !a1 b2 WIN:a2,l'}  # S1, after Bob's c; a2, b2 by the index swap
# ---- the checker ----
err=[]; cnt=dict(states=0,lines=0,forced=0); seen=set()
def live(r,b): return [s for s in SETS.values() if not any(x in b for x in s)]
def bluedone(b): return any(all(x in b for x in s) for s in SETS.values())
def cons(r,b,e): return not (('m' in r or 'l' in r) and e!='r') and not (e=='b' and not ('m' in b and 'l' in b))
def play(r,b,e,steps,where):      # Bob to move in reality. returns new position, or None if Bob has won
    turn='B'
    for st in steps.split():
        if st=='E':
            if e!='f': err.append((where,'e is not free')); 
            e='r'; continue
        if st.startswith('WIN:'):
            w=st[4:].split(','); free=[x for x in D if x not in r and x not in b]
            if turn!='A' or len(w)<2 or not all(x in free and bluedone(b|{x}) for x in w): err.append((where,'double threat wrong'))
            return None
        f=st.startswith('!'); x=st.lstrip('!')
        if x in r or x in b: err.append((where,'edge not free',x)); return None
        if f:
            cnt['forced']+=1
            if turn!='A' or not bluedone(b|{x}): err.append((where,'NOT FORCED',x))
            r=r|{x}; turn='B'
        else:
            if turn!='B': err.append((where,'two moves of Bob in a row',x))
            b=b|{x}; turn='A'
    return r,b,e,turn
def finish(r,b,e,where):          # everything coloured
    if any(all(x in r for x in s) for s in SETS.values()) and not bluedone(b): err.append((where,'red claw at the end'))
    if e=='f' and ('m' in r or 'l' in r): err.append((where,'e free but m or l red'))
def node(r,b,e,N,where):          # Alice to move in reality and in the picture, or Bob to move in the picture (then his strategy may name e if N allows it, otherwise he plays outside)
    k=(r,b,e,id(N));
    if k in seen: return
    seen.add(k); cnt['states']+=1
    if not cons(r,b,e): err.append((where,'not consistent',sorted(r),sorted(b),e)); return
    free=[x for x in D if x not in r and x not in b]
    if not free: finish(r,b,e,where); return
    if e=='f':                    # the strategy names e
        if N is START:
            b1=b|{'c'}
            for a in [x for x in free if x!='c']+['outside']:
                t=AFTER_C.get(a); g=ID
                if t is None and a in ('a2','b2'): t=AFTER_C[S2[a]]; g=S2
                if t is None: t=AFTER_C['else']
                t=' '.join(('!'+g[x[1:]] if x[0]=='!' else x if x.startswith('WIN') and g is ID else 'WIN:'+','.join(g[y] for y in x[4:].split(',')) if x.startswith('WIN') else g[x]) for x in t.split())
                q=play(r|({a} if a!='outside' else set()),b1,e,t,where+' names e, c, '+a); cnt['lines']+=1
                if q:
                    r2,b2,_,turn=q
                    if turn!='A': err.append((where,'tempo'))
                    node(r2,b2,'b',END,where+' names e, c, '+a)
        elif 'name' in N or N.get('l_is_e'):
            q=play(r,b,e,N['name'][0] if 'name' in N else N.get('free_end','l'),where+' names e'); cnt['lines']+=1
            if q:
                if q[3]!='A': err.append((where,'tempo'))
                node(q[0],q[1],'b',N['name'][1] if 'name' in N else END,where+' names e')
        else: err.append((where,'NO ANSWER when the strategy names e',sorted(r),sorted(b)))
    for a in free:                # Alice takes a in the diamond
        w=where+' '+a; cnt['lines']+=1
        if N.get('l_is_e') and a==N.get('free_end','l') and e=='f': node(r|{a},b,'r',dict(pairs=[]) if False else END,w+'(=e)'); continue
        ent=N.get(a); g=ID
        if ent is None:
            for s in N.get('sym',[]):
                if s[a] in N and s[a]!='sym': ent=N[s[a]]; g=s; break
        if ent is not None and a!='name':
            q=play(r|{a},b,e,' '.join(('!'+g[x[1:]]) if x[0]=='!' else x if x=='E' else g[x] for x in ent[0].split()),w)
            if q is None: continue
            r2,b2,e2,turn=q; pic='B' if (e=='f' and e2=='r') else 'A'
            if turn!=pic: err.append((w,'tempo: reality',turn,'picture',pic))
            node(r2,b2,e2,mapnode(ent[1],g),w); continue
        pr=[p for p in N.get('pairs',[]) if a in p]
        if pr:
            o=pr[0][0] if pr[0][1]==a else pr[0][1]
            if o in r: err.append((w,'partner is already red')); continue
            node(r|{a},b|{o},e,N if o not in b else N,w); continue
        # not mentioned in the text: allowed only if the edge no longer matters (it lies in no red set that is still alive, and it is not m or l with e free)
        if any(a in s for s in live(r,b)) or (a in 'ml' and e=='f'): err.append((w,'NO ANSWER IN THE TEXT',sorted(r),sorted(b),'e '+e)); continue
        node(r|{a},b,e,N,w+'(spare)')
memo={}
def mapnode(N,g):                 # the rest of the text read through a symmetry g
    if g is ID: return N
    k=(id(N),tuple(sorted(g.items())))
    if k in memo: return memo[k]
    M={}; memo[k]=M
    for a,v in N.items():
        if a=='pairs': M[a]=[(g[x],g[y]) for x,y in v]
        elif a=='l_is_e': M[a]=v; M['free_end']=g[N.get('free_end','l')]
        elif a=='free_end': pass
        elif a=='sym': M[a]=[{g[x]:g[s[x]] for x in D} for s in v]
        else: M[g[a] if a!='name' else a]=(' '.join(('!'+g[x[1:]]) if x[0]=='!' else x if x=='E' else g[x] for x in v[0].split()),mapnode(v[1],g))
    return M
if __name__=='__main__':
    node(frozenset(),frozenset(),'f',START,'start'); print(cnt); print('problems:',len(err)); [print('  ',x) for x in err[:40]]
