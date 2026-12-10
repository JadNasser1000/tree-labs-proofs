"""Exact independent sign, support, and dimension check on C4 × C2."""
from fractions import Fraction
from itertools import product

G = tuple(product(range(4), range(2)))
points = range(len(G))
index = {g: i for i, g in enumerate(G)}
units = (1, 1j, -1, -1j)

def op(a, b, sign=1):
    return index[((G[a][0] + sign * G[b][0]) % 4, (G[a][1] + sign * G[b][1]) % 2)]

def character(chi, g):
    j, k = G[chi]
    x, y = G[g]
    return units[(j*x + 2*k*y) % 4]

def trans(a):
    return [[a[y][x].conjugate() for y in points] for x in points]

def symbols(a):
    # Unnormalized counting Haar: all entries are Gaussian integers of magnitude < 2^53.
    q = {(x,c): character(c,x).conjugate()*sum(a[x][y]*character(c,y) for y in points) for x,c in product(points,repeat=2)}
    w = {(g,c): sum(a[op(t,g,-1)][t]*character(c,t) for t in points) for g,c in product(points,repeat=2)}
    return q,w

def rank(vectors):
    pivots = {}
    for vector in vectors:
        row = list(map(Fraction,vector))
        for i in sorted(pivots):
            if row[i]:
                factor = row[i]
                row = [x-factor*y for x,y in zip(row,pivots[i])]
        i = next((j for j,x in enumerate(row) if x),None)
        if i is not None:
            pivots[i] = [x/row[i] for x in row]
    return len(pivots)

def exact_int(x):
    assert x == int(x)
    return int(x)

def flatten_hermitian(a):
    assert a == trans(a)
    return [exact_int(a[x][x].real) for x in points]+[exact_int(v) for x in points for y in points if x<y for v in (a[x][y].real,a[x][y].imag)]

def blank():
    return [[0j for _ in points] for _ in points]

columns = []
for x in points:
    for y in points:
        if y < x:
            continue
        for u in ([1] if x==y else [1,1j]):
            a=blank()
            a[x][y],a[y][x] = u,u.conjugate()
            q,_=symbols(a)
            columns.append([exact_int(z.imag) for z in q.values()])

subgroups = [set(a for a in points if mask>>a & 1) for mask in range(1,1<<len(G),2)]
subgroups = [s for s in subgroups if all(op(x,y,-1) in s for x,y in product(s,repeat=2))]
assert any(not a<=b and not b<=a for a,b in product(subgroups,repeat=2))
vectors=[]
for s in subgroups:
    annihilator = {c for c in points if all(character(c,g)==1 for g in s)}
    for a,eta in product(points,repeat=2):
        v=[character(eta,t) if op(t,a,-1) in s else 0j for t in points]
        P=[[v[x]*v[y].conjugate() for y in points] for x in points]
        vectors.append(flatten_hermitian(P))
        q,w=symbols(P)
        for x,c in product(points,repeat=2):
            # The unnormalized vector has squared norm |s|.
            expect = len(s) if op(x,a,-1) in s and op(eta,c,-1) in annihilator else 0
            assert q[x,c]==expect
            expect = len(s)*character(c,a)*character(eta,x).conjugate() if x in s and c in annihilator else 0
            assert w[x,c]==expect
            assert w[op(0,x,-1),op(0,c,-1)]==w[x,c].conjugate()
            assert character(c,x)==1 or w[x,c]==0
dim = len(columns)-rank(columns)
incidence = sum(character(c,g)==1 for g,c in product(points,repeat=2))
assert dim == incidence == rank(vectors)
print(f'C4 × C2: {len(subgroups)} subgroups, {len(vectors)} Haar projectors, {len(G)**2} real Hermitian coordinates.')
print(f'KD-real dimension = characteristic incidence size = real Haar span rank = {dim}.')
print('Both symbol formulas, reversal, incidence support, and every pure packet sign passed.')

