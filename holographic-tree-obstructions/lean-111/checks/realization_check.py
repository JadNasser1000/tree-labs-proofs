"""Sanity check (not part of the Lean proof): the vector S111, exactly as defined in
Ray111/Data.lean, IS the min-cut function of a weighted graph that is not a tree.  So the
hypothesis "min-cut function = lam * S111" of `no_tree_ray111` is satisfiable by graphs, and the
theorem is not vacuous for a trivial reason.

Graph (weights are doubled, so it realizes 2 * S111, i.e. lam = 2):
  bulk 4-cycle  a - b (4),  b - c (2),  c - d (2),  d - a (2)
  pendants      A-d (2), B-d (2), C-a (4), D-b (4), E-a (2), E-c (2), F-b (2), F-c (2), O-c (4)
Label E and label F are each carried by two terminals.

Run:  python3 -I -B checks/realization_check.py      (standard library only)
"""
LABELS = "ABCDEFO"
MASS = {"A": 1, "B": 1, "C": 2, "D": 2, "E": 2, "F": 2, "O": 2}
EXCEPTIONAL = [set("CDE"), set("CDF"), set("EFO"), set("DFO")]


def s111(I):
    I = set(I)
    if I in EXCEPTIONAL or (set(LABELS) - I) in EXCEPTIONAL:
        return 4
    d = sum(MASS[l] for l in I)
    return min(d, 12 - d)


BULK = "abcd"
BULK_EDGES = [("a", "b", 4), ("b", "c", 2), ("c", "d", 2), ("d", "a", 2)]
PENDANTS = [("A", "d", 2), ("B", "d", 2), ("C", "a", 4), ("D", "b", 4), ("E", "a", 2),
            ("E", "c", 2), ("F", "b", 2), ("F", "c", 2), ("O", "c", 4)]


def min_cut(I):
    best = None
    for bits in range(1 << len(BULK)):
        spin = {v: (bits >> i) & 1 for i, v in enumerate(BULK)}
        cost = sum(w for u, v, w in BULK_EDGES if spin[u] != spin[v])
        cost += sum(w for l, v, w in PENDANTS if spin[v] != (1 if l in I else 0))
        best = cost if best is None else min(best, cost)
    return best


def main():
    count = 0
    for m in range(1 << len(LABELS)):
        I = {l for i, l in enumerate(LABELS) if (m >> i) & 1}
        assert min_cut(I) == 2 * s111(I), (sorted(I), min_cut(I), s111(I))
        assert s111(I) == s111(set(LABELS) - I)
        count += 1
    print(f"PASS: the 4-cycle graph realizes 2 * S111 on all {count} label sets")


if __name__ == "__main__":
    main()
