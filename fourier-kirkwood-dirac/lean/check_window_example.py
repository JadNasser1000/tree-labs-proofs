"""Exact finite check of the new Fourier and KD phase conventions (Python standard library)."""
from itertools import product


def main():
    points = list(product(range(4), repeat=2))
    roots = (1, 1j, -1, -1j)
    # G = (Z/4)^2, U = {0} x Z/4. The mass per point is four.
    # m(U) = 16; dual mass per point = 1/64. All complex values below
    # are Gaussian integers scaled by powers of two and exactly representable.
    def char(b, x):
        return roots[(b[0] * x[0] + b[1] * x[1]) % 4]

    def vector(a, b, x):
        return char(b, x) / 4 if x[0] == a[0] else 0

    cases = 0
    wrong_phase_disagreements = 0
    for a, b in product(points, repeat=2):
        v = {x: vector(a, b, x) for x in points}
        assert 4 * sum(abs(z) ** 2 for z in v.values()) == 1
        fourier = {k: 4 * sum(v[x] * char(k, x).conjugate() for x in points) for k in points}
        assert sum(abs(z) ** 2 for z in fourier.values()) / 64 == 1
        for k in points:
            expected = 4 * char(b, a) * char(k, a).conjugate() if k[1] == b[1] else 0
            assert fourier[k] == expected
            for x in points:
                rectangle = int(x[0] == a[0] and k[1] == b[1])
                product_value = v[x] * fourier[k].conjugate()
                assert char(k, x).conjugate() * product_value == rectangle
                wrong_phase_disagreements += char(k, x) * product_value != rectangle
                cases += 1
    assert wrong_phase_disagreements > 0
    print(f"{cases} exact normalized KD entries passed; reversed phase changed {wrong_phase_disagreements} entries.")


if __name__ == "__main__":
    main()
