"""Exact finite checks of Weyl phases, incidence coverage and real span."""
from functools import cache
from itertools import product
from math import lcm

PRIME = 1009


def poly_quotient(poly, monic):
    """Integer long division by a monic polynomial known to divide poly."""
    out = [0] * (len(poly) - len(monic) + 1)
    work = list(poly)
    for i in reversed(range(len(out))):
        out[i] = work[i + len(monic) - 1]
        for j, coeff in enumerate(monic):
            work[i + j] -= out[i] * coeff
    assert not any(work)
    return out


@cache
def cyclotomic(n):
    phi = [-1] + [0] * (n - 1) + [1]
    for divisor in range(1, n):
        if n % divisor == 0:
            phi = poly_quotient(phi, cyclotomic(divisor))
    return phi


def roots(n):
    phi = cyclotomic(n)
    power = [1] + [0] * (len(phi) - 2)
    result = []
    for _ in range(n):
        result.append(tuple(power))
        shifted = [0] + power
        power = [a - shifted[-1] * b for a, b in zip(shifted, phi[:-1])]
    assert tuple(power) == result[0]
    return result


def row_rank(rows):
    """Rank in the prime field. A nonzero minor certifies a rational lower bound."""
    basis = {}
    for row in rows:
        row = [x % PRIME for x in row]
        for i, value in enumerate(row):
            if not value:
                continue
            if i not in basis:
                inverse = pow(value, -1, PRIME)
                basis[i] = [inverse * x % PRIME for x in row]
                break
            row[i:] = [(x - value * y) % PRIME for x, y in zip(row[i:], basis[i][i:])]
    return len(basis)


def all_subgroups(add):
    seen = {frozenset({0})}
    queue = list(seen)
    while queue:
        h = queue.pop()
        for a in range(len(add)):
            if a in h:
                continue
            extended = set(h)
            shift = a
            while shift not in h:
                extended.update(add[shift][x] for x in h)
                shift = add[shift][a]
            k = frozenset(extended)
            if k not in seen:
                seen.add(k)
                queue.append(k)
    return sorted(seen, key=lambda h: (len(h), sorted(h)))


def representatives(subgroup, add):
    seen = set()
    for a in range(len(add)):
        if a not in seen:
            yield a
            seen.update(add[a][x] for x in subgroup)


def check_group(moduli):
    points = list(product(*(range(n) for n in moduli)))
    order = len(points)
    period = lcm(*moduli)
    root = roots(period)
    ids = {p: i for i, p in enumerate(points)}
    add = [[ids[tuple((x + y) % n for x, y, n in zip(a, b, moduli))]
            for b in points] for a in points]
    phase = [[sum(x * y * (period // n) for x, y, n in zip(a, b, moduli)) % period
              for b in points] for a in points]
    incidence = {(g, k) for g in range(order) for k in range(order) if phase[k][g] == 0}
    covered = set()
    projectors = []
    checked = 0
    subgroups = all_subgroups(add)
    for h in subgroups:
        ann = {k for k in range(order) if all(phase[k][x] == 0 for x in h)}
        rect = set(product(h, ann))
        assert len(rect) == order
        covered.update(rect)
        for a in representatives(h, add):
            coset = {add[a][x] for x in h}
            for beta in representatives(ann, add):
                projectors.append((h, coset, beta))
                for t in range(order):
                    entries = [(x, add[x][t]) for x in coset if add[x][t] in coset]
                    for k in range(order):
                        # |H| times Tr(P M_k T_t), from the position matrix of P.
                        value = [0] * len(root[0])
                        for x, y in entries:
                            exponent = phase[beta][x] - phase[beta][y] + phase[k][y]
                            for j, c in enumerate(root[exponent % period]):
                                value[j] += c
                        expected = root[(phase[k][a] - phase[beta][t]) % period]
                        scale = len(h) if (t, k) in rect else 0
                        assert value == [scale * c for c in expected]
                        checked += 1
    assert covered == incidence

    # Gram matrix of |H| P (real Hilbert-Schmidt inner product).
    # Sum a character over a coset intersection and take its squared modulus.
    gram = []
    for h, a, beta in projectors:
        row = []
        for k, b, gamma in projectors:
            meet = h & k
            same_phase = all(phase[beta][x] == phase[gamma][x] for x in meet)
            row.append(len(meet) ** 2 if a & b and same_phase else 0)
        gram.append(row)
    rank = row_rank(gram)
    assert rank == len(incidence)
    label = "x".join(f"C{n}" for n in moduli)
    print(f"{label}: subgroups={len(subgroups)}, projectors={len(projectors)}, "
          f"incidences={len(incidence)}, Gram rank mod {PRIME}={rank}, exact traces={checked}")


if __name__ == "__main__":
    for group in [(1,), (4,), (6,), (2, 2), (4, 2), (3, 3), (12,), (4, 4)]:
        check_group(group)
    print("PASS exact cyclotomic trace formula, full rectangle cover, real-rank certificates")

