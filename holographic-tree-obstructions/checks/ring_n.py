"""Exact min-cut profile of the unit n-cycle with one unit pendant per vertex.
Checks, for each n, exactly the entropy facts the #207 proof uses:
 singles=1, all pairs=2 (additive), windows {i-1,i,i+1}=2, triples {t,t+2,t+3}=3 (additive),
 purity, and the combinatorial arc lemma: any set of window centres with pairwise
 intersecting windows lies in an arc of length <=2 (true iff n>=7)."""
import itertools, sys
def S(n, Q):
    best = None
    Q = set(Q)
    for mask in range(1 << n):                      # bulk spins
        cost = 0
        for v in range(n):
            a = mask >> v & 1; b = mask >> ((v + 1) % n) & 1
            cost += a != b                           # ring edge
            cost += a != (v in Q)                    # pendant
        best = cost if best is None or cost < best else best
    return best
def arc_lemma(n):
    W = [frozenset({(i-1) % n, i, (i+1) % n}) for i in range(n)]
    for r in range(1, n + 1):
        for J in itertools.combinations(range(n), r):
            if all(W[a] & W[b] for a, b in itertools.combinations(J, 2)):
                if not any(all((j - s) % n <= 2 for j in J) for s in range(n)):
                    return False, J
    return True, None
for n in range(5, 13):
    ok = all(S(n, [i]) == 1 for i in range(n))
    ok &= all(S(n, p) == 2 for p in itertools.combinations(range(n), 2))
    ok &= all(S(n, [(i-1) % n, i, (i+1) % n]) == 2 for i in range(n))
    ok &= all(S(n, [t, (t+2) % n, (t+3) % n]) == 3 for t in range(n))
    ok &= S(n, range(n)) == 0
    lem, bad = arc_lemma(n)
    print(f"n={n:2d}  entropy facts used by proof: {'OK' if ok else 'FAIL'}   arc lemma: {'holds' if lem else 'FAILS at centres '+str(bad)}")
