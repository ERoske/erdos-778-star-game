"""Lemma 5 of the note, checked on every order of the contacts.

Two damaged vertices a and b are joined to a path.  An order is a word: 'a' or 'b' for a contact of one of them, 'B' for
a common contact (there is at most one).  Each of them has at most 4 contacts, and at least one of them has 3 or 4.
For each of the 600 words the program takes the trick that the proof of Lemma 5 chooses and checks, for every answer
of Alice at the other damaged vertex, that one of the five paths has at most one contact of this vertex left and does not
contain the new red edge's end.  (That the inner vertices of Q_3 and Q_4 are no anchors is not checked here;
joining_tests.cpp does that.)

    python contact_orders.py        the choice of the proof
    python contact_orders.py 1      deliberate mistake: the trick at the vertex whose contacts lie inside the other one's
    python contact_orders.py 2      deliberate mistake: no special treatment of a common contact

Exit code: 0 the choice always works, 1 it does not.
"""
import itertools
import sys

MISTAKE = int(sys.argv[1]) if len(sys.argv) > 1 else 0


def belongs(c, h):
    return c == h or c == 'B'


def words():
    for n in range(3, 9):
        for w in itertools.product('abB', repeat=n):
            ca, cb = (sum(belongs(c, h) for c in w) for h in 'ab')
            if w.count('B') <= 1 and max(ca, cb) in (3, 4):
                yield ''.join(w)


def works(w, h, p):
    """The trick at h with the middle contact number p of the word."""
    other = 'b' if h == 'a' else 'a'
    own = [i for i, c in enumerate(w) if belongs(c, h)]
    con = [i for i, c in enumerate(w) if belongs(c, other)]
    first, last, every = own[0], own[-1], range(len(w))
    five = [{i for i in every if i <= p},                            # Q_1
            {i for i in every if i >= p},                            # Q_2
            {i for i in every if i <= first or i >= last},           # Q_0
            {i for i in every if i <= first or p <= i <= last},      # Q_3 (contains at most this)
            {i for i in every if first <= i <= p or i >= last}]      # Q_4 (contains at most this)
    answers = con + ([None] if len(con) < 4 else [])                 # None: an edge to a vertex that is no contact
    for x in answers:
        if not any(x not in q and (x != p or q is five[2]) and sum(i in q and i != x for i in con) <= 1 for q in five):
            return False
    return True


def choice(w):
    """All tricks that the proof allows (Case 1 and 2: several, Case 3: one)."""
    a = [i for i, c in enumerate(w) if c in 'aB']
    b = [i for i, c in enumerate(w) if c in 'bB']
    common = w.find('B')
    if len(b) < 3:
        return [('a', p) for p in a[1:-1]]                           # Case 1
    if len(a) < 3:
        return [('b', p) for p in b[1:-1]]
    if common < 0 or MISTAKE == 2:                                   # Case 2
        a_inside = b[0] < a[0] and a[-1] < b[-1]
        b_inside = a[0] < b[0] and b[-1] < a[-1]
        if MISTAKE == 1:
            a_inside, b_inside = b_inside, a_inside
        return ([('a', p) for p in a[1:-1]] if not a_inside else []) + ([('b', p) for p in b[1:-1]] if not b_inside else [])
    if a[0] == common == b[0]:                                       # Case 3a
        return [('a', a[-2])] if a[-2] > b[-2] else [('b', b[-2])]
    if a[-1] == common == b[-1]:
        return [('a', a[1])] if a[1] < b[1] else [('b', b[1])]
    if a[0] == common:                                               # Case 3b
        return [('a', a[-2])] if b[-1] < a[-2] else [('b', common)]
    if b[0] == common:
        return [('b', b[-2])] if a[-1] < b[-2] else [('a', common)]
    if a[-1] == common:
        return [('a', a[1])] if b[0] > a[1] else [('b', common)]
    if b[-1] == common:
        return [('b', b[1])] if a[0] > b[1] else [('a', common)]
    (x, hx), (y, hy) = ((a, 'a'), (b, 'b')) if a[0] < b[0] else ((b, 'b'), (a, 'a'))      # Case 3c
    if y[-1] < x[-1] or len(y) - 1 - y.index(common) == 1:
        return [(hx, common)]
    if x.index(common) == 1:
        return [(hy, common)]
    if y[-2] > x[-1] and not x[1] < y[0]:
        return [(hy, y[-2])]
    return [(hx, x[1])]


number, wrong = 0, []
for w in words():
    number += 1
    tricks = choice(w)
    if not tricks or not all(works(w, h, p) for h, p in tricks):
        wrong.append(w)
print(number, 'orders, the choice fails for', len(wrong), wrong[:5])
sys.exit(1 if wrong else 0)
