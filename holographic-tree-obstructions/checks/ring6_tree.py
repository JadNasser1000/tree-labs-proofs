"""Exact check: does the 3-arm tree with split odd labels realize the
equal-weight six-label ring profile (unit 6-cycle + unit pendants)?"""
from itertools import combinations, product
from fractions import Fraction as Fr
def mincut(edges, term, S):
    bulk = sorted({u for e in edges for u in e[:2]} - set(term), key=str)
    best = None
    for bits in product((0, 1), repeat=len(bulk)):
        lab = dict(zip(bulk, bits)); lab.update({t: int(term[t] in S) for t in term})
        c = sum(w for u, v, w in edges if lab[u] != lab[v])
        best = c if best is None or c < best else best
    return best
n = 6; L = range(n)
ring = [(('b',i),('b',(i+1)%n),1) for i in L] + [(('b',i),('t',i),1) for i in L]
rterm = {('t',i): i for i in L}
h = Fr(1, 2)
tree = [('c','p0',1),('c','p2',1),('c','p4',1)]
term = {}
k = 0
def leaf(site, label, w):
    global k
    k += 1; term[('L',k)] = label; tree.append((site, ('L',k), w))
for e in (0, 2, 4):
    leaf('p%d'%e, e, 1)
    leaf('p%d'%e, (e+1)%n, h)
    leaf('p%d'%e, (e-1)%n, h)
bad = []
for r in range(1, n):
    for S in combinations(L, r):
        a, b = mincut(ring, rterm, set(S)), mincut(tree, term, set(S))
        if a != b: bad.append((S, a, b))
print('six-label ring profile vs 3-arm split-odd tree: %d/%d subsets agree' % (62-len(bad), 62))
print('mismatches:', bad[:5])
# Negative controls: tamper each bulk edge weight and each half-weight leaf; every change must be detected.
import copy
base = list(tree)
detected = 0
for i, (u, v, w) in enumerate(base):
    t2 = list(base); t2[i] = (u, v, w + h)
    if any(mincut(t2, term, set(S)) != mincut(ring, rterm, set(S)) for r in range(1, n) for S in combinations(L, r)):
        detected += 1
print('tamper controls detected: %d/%d single-weight perturbations' % (detected, len(base)))
# Seven-label analogue of the same construction must fail (consistent with the #207 theorem).
