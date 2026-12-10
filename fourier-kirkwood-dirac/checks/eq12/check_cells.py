"""Exact checks of KD compression and Haar lifts using cyclotomic integer coordinates."""
from functools import lru_cache


@lru_cache(None)
def root_vector(order, prime, exponent):
    """Coordinates of zeta^exponent modulo Phi_(p^k), in ascending powers."""
    step = order // prime
    degree = order - step
    exponent %= order
    if exponent < degree:
        return tuple(int(i == exponent) for i in range(degree))
    base = exponent - degree
    return tuple(-int(i % step == base) for i in range(degree))


def same_sum(order, prime, exponents, multiplicity, target=0):
    result = [0] * (order - order // prime)
    for exponent in exponents:
        for i, coeff in enumerate(root_vector(order, prime, exponent % order)):
            result[i] += coeff
    expected = root_vector(order, prime, target % order)
    return all(c == multiplicity * d for c, d in zip(result, expected))


def check_case(n, p):
    sizes = [1]
    while sizes[-1] < n:
        sizes.append(sizes[-1] * p)
    sections = compressions = lifts = 0
    for v in sizes:
        for u in (m for m in sizes if m <= v):
            sections += 1
            rank = v // u
            # Every E_xy is tested, in the unique spatial row containing x.
            # Other rows have zero on both sides by the delta at x.
            # b ranges over dual-block representatives, j over quotient characters.
            for x in range(n):
                for y in range(n):
                    diff = y - x
                    inside = diff % (n // v) == 0
                    for b in range(u):
                        for j in range(rank):
                            k = b + u * j
                            # Left: integrate the ambient table over a frequency cell.
                            terms = ((k + h) * diff for h in range(0, n, v))
                            # Right: compress E_xy in the modulated spatial basis,
                            # then apply the finite Fourier table. Both sides scaled by n.
                            weight = (n // v) if inside else 0
                            assert same_sum(n, p, terms, weight, k * diff)
                            compressions += 1
            # H is the preimage of a subgroup of F. For every translated and
            # modulated lifted Haar vector, evaluate its ambient KD numerator.
            for h in (m for m in sizes if u <= m <= v):
                for a in range(n // h):
                    support = range(a, n, n // h)
                    for b in range(h):
                        for x in support:
                            for k in range(n):
                                terms = ((k - b) * (y - x) for y in support)
                                assert same_sum(n, p, terms, h if (k - b) % h == 0 else 0)
                                lifts += 1
    return sections, compressions, lifts


if __name__ == "__main__":
    for n, p in [(4, 2), (8, 2), (9, 3), (16, 2), (25, 5)]:
        sections, compressions, lifts = check_case(n, p)
        print(f"C{n}: {sections} intervals, {compressions} compression coefficients, "
              f"{lifts} lifted Haar values")
    print("PASS exact cyclotomic coordinates")

