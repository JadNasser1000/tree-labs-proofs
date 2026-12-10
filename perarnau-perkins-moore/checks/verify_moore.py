"""Verify the two Moore graphs and the modular independent-set obstruction.

Run with Python 3.8+; no packages or network needed. Optionally pass a
directory containing pg29.txt, pg29gens.txt, hughes9.txt, hughes9gens.txt
from https://ericmoorhouse.org/pub/planes/ to verify the catalogue labels.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from pathlib import Path


SINGER = (0, 1, 7, 16, 27, 56, 60, 68, 70, 73)
HUGHES = """
034 02 05 06 0 - -
06 - - 145 7 0b 05
0 8 4 7 235b c a
08 - 367 - c 4a 13
02 367 - - 8 38 4b
- 27 18 ac b 01a -
- 06 8a 27 c - 09c
"""
# Indices of Moorhouse's generators, numbered from zero and applied left to right.
WORDS = {
    "pg29": "1588139986987973091141707536455681518844729405576169871689",
    "hughes9": "020320034",
}


def build_graphs():
    classical = [{(x + d) % 91 for d in SINGER} for x in range(91)]
    table = [row.split() for row in HUGHES.strip().splitlines()]
    assert len(table) == 7 and all(len(row) == 7 for row in table)
    hughes = []
    for row in table:
        for x in range(13):
            neighbors = {13*j + (x + int(c, 16)) % 13
                         for j, offsets in enumerate(row) if offsets != "-" for c in offsets}
            hughes.append(neighbors)
    return classical, hughes


def plane_axioms(rows):
    # The vertices are 91 points and 91 lines in disjoint parts of a simple graph.
    assert len(rows) == 91 and all(len(row) == 10 for row in rows)
    assert set.union(*rows) == set(range(91))
    columns = [{i for i, row in enumerate(rows) if j in row} for j in range(91)]
    assert all(len(col) == 10 for col in columns)
    for side in (rows, columns):
        assert all(len(a & b) == 1 for a, b in combinations(side, 2))
    # Three noncollinear points give a 6-cycle; the pair axioms forbid a 4-cycle.
    assert any(not (rows[0] & rows[1] & row) for row in rows[2:])
    assert 2*len(rows) == 2*(1 + 9 + 9**2)


def cycles(permutation):
    assert sorted(permutation) == list(range(len(permutation)))
    result = []
    visited = set()
    for start in range(len(permutation)):
        if start in visited:
            continue
        cycle = []
        v = start
        while v not in visited:
            visited.add(v)
            cycle.append(v)
            v = permutation[v]
        assert v == start
        result.append(cycle)
    return result


def subsets(values):
    for k in range(len(values) + 1):
        yield from combinations(values, k)


def check_counts(rows, shift):
    # Same point and line permutation in the cyclic labellings of both graphs.
    for i, row in enumerate(rows):
        assert {shift[j] for j in row} == rows[shift[i]]
    orbits = cycles(shift)
    assert len(orbits) == 7 and all(len(c) == 13 for c in orbits)
    line_orbits = list(map(set, orbits))
    quotient = [{j for j, block in enumerate(line_orbits) if block & rows[point_orbit[0]]}
                for point_orbit in orbits]
    # Count from the quotient by summing over point subsets.
    total = sum(2**(7 - len(set().union(*(quotient[i] for i in selected))))
                for selected in subsets(range(7)))
    # Independently lift possible fixed subsets on both sides to the full graph.
    fixed_point_sets = [set().union(*(orbits[i] for i in S)) for S in subsets(range(7))]
    blocked = [set().union(*(rows[i] for i in points)) for points in fixed_point_sets]
    by_size = Counter()
    for (points, used), lines in product(zip(fixed_point_sets, blocked), fixed_point_sets):
        if used.isdisjoint(lines):
            by_size[len(points) + len(lines)] += 1
    assert sum(by_size.values()) == total
    return total, by_size


def identify(rows, catalogue, name):
    original = [set(map(int, line.split())) for line in
                (catalogue / (name + ".txt")).read_text().splitlines() if line.strip()]
    raw = list(map(int, (catalogue / (name + "gens.txt")).read_text().split()))
    assert len(raw) % 182 == 0
    generators = [raw[k:k+182] for k in range(0, len(raw), 182)]
    perm = list(range(182))
    for letter in WORDS[name]:
        generator = generators[int(letter)]
        perm = [generator[x] for x in perm]
    if name == "hughes9":
        perm = [perm[x] for x in perm]
    orbits = cycles(perm)
    half = len(orbits) // 2
    points = [v for block in orbits[:half] for v in block]
    lines = [v-91 for block in orbits[half:] for v in block]
    assert sorted(points) == sorted(lines) == list(range(91))
    assert all({lines[j] for j in row} == original[points[i]] for i, row in enumerate(rows))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--catalogue", type=Path)
    opts = parser.parse_args()
    classical, hughes = build_graphs()
    fixed_polynomials = {}
    for name, rows, shift, expected in (
        ("pg29", classical, [(x+7) % 91 for x in range(91)], 255),
        ("hughes9", hughes, [13*(x//13) + (x+1) % 13 for x in range(91)], 279),
    ):
        plane_axioms(rows)
        fixed, fixed_polynomials[name] = check_counts(rows, shift)
        assert fixed == expected
        if opts.catalogue:
            identify(rows, opts.catalogue, name)
        print(f"{name}: 182 vertices, degree 10, girth 6; {fixed} fixed sets; total = {fixed%13} mod 13")
    assert 255 % 13 != 279 % 13
    diff = [fixed_polynomials["hughes9"][k] - fixed_polynomials["pg29"][k]
            for k in range(183)]
    assert [(k, a) for k, a in enumerate(diff) if a] == [(26, 12), (39, 12)]


if __name__ == "__main__":
    main()
