"""Exact checks for the quantum-setting note. Standard library only."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

# Real symmetric 2 x 2 matrices use (top left, off-diagonal, bottom right).
unit = (1, 0, 1)
zero = (0, 0, 0)
z = (1, 0, -1)
x = (0, 1, 0)


def add(*terms):
    return tuple(map(sum, zip(*terms)))


def scale(a, matrix):
    return tuple(a * entry for entry in matrix)


def projector(z_part, x_part):
    return scale(Q(1, 2), add(unit, scale(z_part, z), scale(x_part, x)))


def joint(a, b):
    return Q(a[0]*b[0] + 2*a[1]*b[1] + a[2]*b[2], 2)


def cells(settings, outcomes):
    # None denotes the free coordinate of a line.
    lines = []
    for i in range(settings):
        line = [0] * settings
        line[(i - 1) % settings] = 1
        line[i] = None
        lines.append(tuple(line))
    for line in lines:
        yield line
    for point in product(range(outcomes), repeat=settings):
        if all(any(a is not None and a != b for a, b in zip(line, point)) for line in lines):
            yield point


def many_alice(settings, outcomes):
    all_cells = list(cells(settings, outcomes))
    assert len(all_cells) == outcomes**settings - settings*(outcomes - 1)
    alice_effects = []
    for i in range(settings):
        plus = projector(1, 0) if i == 0 else projector(0, 1) if i == 1 else unit
        alice_effects.append([plus, add(unit, scale(-1, plus))] + [zero]*(outcomes-2))
    bob = []
    total = Q(0)
    for cell_id, cell in enumerate(all_cells):
        effect = zero
        if cell_id == 1:  # L_2, with one-based indexing in the paper
            effect = unit
        elif cell_id == 2:  # L_3
            effect = projector(Q(3, 5), -Q(4, 5))
        elif cell == (0,)*settings:
            effect = projector(Q(3, 5), Q(4, 5))
        bob.append(effect)
        prescribed = [alice_effects[i][c] for i, c in enumerate(cell) if c is not None]
        total += sum(joint(a, effect) for a in prescribed) - (len(prescribed)-1)*joint(unit, effect)
    assert total == Q(6, 5)
    return all_cells, [a[1] for a in alice_effects], bob


def two_alice(outcomes):
    r, c = projector(1, 0), projector(0, 1)
    total = 1 + (outcomes-2)*joint(r, unit) - joint(c, unit)
    for i, j in product(range(1, outcomes), repeat=2):
        b = projector(Q(3, 5), -Q(4, 5)) if (i, j) == (1, 1) else unit if i == 1 else zero
        total += joint(c if j == 1 else zero, b) - joint(r if i == 1 else zero, b)
    b_star = projector(-Q(3, 5), -Q(4, 5))
    total += joint(add(r, c, scale(-1, unit)), b_star)
    assert total == -Q(1, 5)


def coordinates(alice, bob, joint_probability):
    return [1, *alice, *bob, *(joint_probability(i, j) for i in range(len(alice)) for j in range(len(bob)))]


def local_vertex(a, b):
    return coordinates(a, b, lambda i, j: a[i]*b[j])


def five_setting_example():
    all_cells, alice, bob = many_alice(3, 2)
    saturating = []
    for a, b in product(product(range(2), repeat=3), product(range(2), repeat=5)):
        score = 1 + sum(bit*(sum(c != a[i] for i, c in enumerate(cell) if c is not None)-1)
                        for bit, cell in zip(b, all_cells))
        assert score >= 0
        if score == 0:
            saturating.append(local_vertex(a, b))
    p0 = [Q(sum(col), len(saturating)) for col in zip(*saturating)]
    q = coordinates([joint(v, unit) for v in alice], [joint(unit, v) for v in bob],
                    lambda i, j: joint(alice[i], bob[j]))
    p = [(63*u + v)/64 for u, v in zip(p0, q)]
    score = Q(0)
    for j, cell in enumerate(all_cells):
        bob_one = p[4+j]
        fixed = [(i, bit) for i, bit in enumerate(cell) if bit is not None]
        score -= (len(fixed)-1)*bob_one
        for i, bit in fixed:
            both_one = p[9+5*i+j]
            score += both_one if bit else bob_one - both_one
    assert score == 1 + Q(1, 320)
    return p, len(saturating)


def restriction(p, drop):
    keep = [i for i in range(5) if i != drop]
    return [*p[:4], *(p[4+j] for j in keep), *(p[9+5*i+j] for i in range(3) for j in keep)]


def main():
    for settings, outcomes in [(3, 2), (3, 5), (4, 4), (5, 3), (6, 2)]:
        many_alice(settings, outcomes)
    for outcomes in range(2, 10):
        two_alice(outcomes)
    p, count = five_setting_example()
    certificates = json.loads(Path(__file__).with_name('five-setting-local-models.json').read_text())
    assert len(certificates) == 5
    for drop, terms in enumerate(certificates):
        total = [Q(0)]*20
        for a, b, weight in terms:
            weight = Q(weight)
            assert len(a) == 3 and len(b) == 4 and set(a+b) <= {0, 1} and weight > 0
            total = [s + weight*v for s, v in zip(total, local_vertex(a, b))]
        assert total == restriction(p, drop)
    print(f"Raw quantum margin 1/5 in both families. Example: {count} saturating vertices, "
          "full violation 1/320, all five exact local decompositions pass.")


if __name__ == '__main__':
    main()
