# diamond_search.py: Lemma 7 (Section 9 of Star-game-cubic-graphs.pdf, Version 2) by exact search.  Reality: a piece with the edges m, l (which may lie in ANY sets of the rest) and private edges; picture: ONE edge e in place of m and l.
# Exact search over (colours of the piece, colour of e, who is to move).  Carried over: m or l red => e red;  e blue => m and l blue;  no red set of the piece unless there is a blue one.
import sys; from functools import lru_cache
sys.setrecursionlimit(100000)
def bits(m):
    while m:
        b=m&-m; m^=b; yield b
def diamond():
    n=['m','l','a1','a2','c','b1','b2']; S=[('m','a1','a2'),('a1','c','b1'),('a2','c','b2'),('b1','b2','l')]; return n,S,S
def search(names,RED,BLUE,relaxed=False,exchange=True,start=(0,0,0)):
    ix={e:1<<i for i,e in enumerate(names)}; R=[sum(ix[e] for e in s) for s in RED]; Bl=[sum(ix[e] for e in s) for s in BLUE]; F=(1<<len(names))-1; ML=3   # m = bit 0, l = bit 1
    done=lambda S,c:any(s&c==s for s in S)
    @lru_cache(None)
    def atB(r,b): return done(Bl,b) or any(atA(r,b|x) for x in bits(F&~(r|b)))          # attack, Bob to move
    @lru_cache(None)
    def atA(r,b):                                                                           # attack, Alice to move
        if done(Bl,b): return True
        f=F&~(r|b); return bool(f) and all(atB(r|x,b) for x in bits(f))
    def cons(r,b,e):      # e: 0 free, 1 red, 2 blue.  relaxed: e blue with m or l still FREE is not yet a contradiction
        if r&ML and e!=1: return False
        return e!=2 or b&ML==ML or (relaxed and not r&ML)
    @lru_cache(None)
    def A(r,b,e):
        if atA(r,b): return True
        if not cons(r,b,e): return False
        f=F&~(r|b)
        if not f and e: return not done(R,r) and (e!=2 or b&ML==ML)
        for a in bits(f):
            r2=r|a
            if atB(r2,b): continue
            if a&ML and e==0:
                if not B(r2,b,1): return False
                continue
            if not (A(r2,b,e) or any(A(r2,b|x,e) for x in bits(f&~a)) or B(r2,b,e) or (e==0 and B(r2,b,1))): return False
        return e!=0 or V(r,b,e,1)
    @lru_cache(None)
    def B(r,b,e): return V(r,b,e,0) and (e!=0 or V(r,b,e,1))
    @lru_cache(None)
    def V(r,b,e,f):       # f = 1: the strategy names e;  f = 0: a move in the rest
        if atB(r,b): return True
        free=F&~(r|b)
        if cons(r,b,e):
            if f==0 and A(r,b,e): return True
            if f==1 and (A(r,b,2) or any(A(r,b|x,2) for x in bits(free))): return True
        if exchange:
            for x in bits(free):
                if atB(r,b|x) and all(atB(r|c,b|x) or (not (c&ML and e==0) and V(r|c,b|x,e,f)) for c in bits(free&~x)): return True
        return False
    a=A(*start); b=B(*start); n=A.cache_info().currsize+B.cache_info().currsize; return int(a),int(b),n,V.cache_info().currsize
if __name__=='__main__':
    n,R,B=diamond()
    print('Lemma 7, all free: (Alice to move, Bob to move, positions A+B, positions V)',search(n,R,B)); print('   relaxed consistency',search(n,R,B,relaxed=True)); print('   without the exchange (V4)',search(n,R,B,exchange=False))
    print('controls (expected no):'); print('   the four sets count only for Alice',search(n,R,[])); print('   q and r do not count for Bob',search(n,R,[B[0],B[3]])); print('   p does not count for Bob',search(n,R,B[1:]))
    T=['m','l','a','b','c']; tr=[('m','a','b'),('l','a','c')]; print('   path of 2 vertices with a double edge',search(['m','l','a','b'],[('m','a','b'),('a','b','l')],[('m','a','b'),('a','b','l')]))
    print('   one vertex {m,l,z}, z private',search(['m','l','z'],[('m','l','z')],[('m','l','z')])); print('expected yes: only blue sets',search(n,[],B),' no sets at all (m, l two edges for one)',search(['m','l'],[],[]))
