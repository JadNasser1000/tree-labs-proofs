"""Independent exact review of the three-spin certificate. Standard library only.

Run without arguments to regenerate all coefficients and controls.
An optional submitted .zip adds a coefficient-by-coefficient comparison.
The output consists of JSON. No candidate program is loaded or run.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations, product
import argparse
import json
from math import prod
from pathlib import Path
from zipfile import ZipFile


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Envelope:
    """Upper bounds for total degree and sum of absolute integer coefficients."""
    degree: int
    norm: int

    @staticmethod
    def lift(x):
        return x if isinstance(x, Envelope) else Envelope(0, abs(x))

    def __add__(self, other):
        other = self.lift(other)
        return Envelope(max(self.degree, other.degree), self.norm+other.norm)

    __radd__ = __add__

    def __neg__(self):
        return self

    def __sub__(self, other):
        return self + other

    def __rsub__(self, other):
        return self + other

    def __mul__(self, other):
        other = self.lift(other)
        if not self.norm or not other.norm:
            return Envelope(0,0)
        return Envelope(self.degree+other.degree, self.norm*other.norm)

    __rmul__ = __mul__


@dataclass(frozen=True)
class Dual:
    value: object
    slope: object = 0

    @staticmethod
    def lift(x):
        return x if isinstance(x, Dual) else Dual(x)

    def __add__(self, other):
        other = self.lift(other)
        return Dual(self.value + other.value, self.slope + other.slope)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.value, -self.slope)

    def __sub__(self, other):
        return self + (-self.lift(other))

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = self.lift(other)
        return Dual(self.value * other.value,
                    self.slope * other.value + self.value * other.slope)

    __rmul__ = __mul__


def det3(t):
    return sum(t[0][i] * (t[1][(i+1)%3] * t[2][(i+2)%3]
                        - t[1][(i+2)%3] * t[2][(i+1)%3]) for i in range(3))


def numerators(bonds, order):
    # The formal derivative is in the *original* bond a, even on a tie.
    a,b,c = (Dual(x, int(i==0)) for i,x in enumerate(bonds))
    edges = [[0,a,b], [a,0,c], [b,c,0]]
    nums = [[0]*3 for _ in range(3)]
    sums, H, den = [], [], []
    for i in range(3):
        j,k = [z for z in range(3) if z != i]
        x,y = edges[i][j],edges[i][k]
        sums.append(x+y)
        H.append(1+x*y)
        den.append((x+y)*(1+x*y))
        nums[i][j] = y*(x-1)*(x+1)
        nums[i][k] = x*(y-1)*(y+1)
    # det(z D-N) = G z^3 - A_N z - B_N. Evaluate at z=0 and 1.
    G = prod(den)
    Bn = det3(nums)
    DminusN = [[(den[i] if i==j else 0) - nums[i][j] for j in range(3)] for i in range(3)]
    An = G - Bn - det3(DminusN)
    def quotient_direction(num, denom):
        return num.slope*denom.value - num.value*denom.slope
    Af = quotient_direction(An, G)
    Bf = quotient_direction(Bn, G)
    small = bonds[order[0]]*bonds[order[1]]
    results = [Af+Bf, (small-1)*Af + (small+1)*Bf]
    for i in range(3):
        j,k = [z for z in range(3) if z!=i]
        denom = den[i]*H[j]*H[k]
        # 1-Q^2 1 = (1-Q1) + Q(1-Q1), with 1-(Q1)_j=2/H_j.
        deficit = 2*(sums[i]*H[j]*H[k] + nums[i][j]*H[k] + nums[i][k]*H[j])
        results.append(-quotient_direction(deficit, denom))
    return results


NAMES = ('A_prime_plus_B_prime','s_A_prime_plus_B_prime',
         'Q_squared_derivative_site_0','Q_squared_derivative_site_1',
         'Q_squared_derivative_site_2')
WIDTH = 20
LIMB_BYTES = 16
RADIX = 1 << (8*LIMB_BYTES)
GAPS = tuple(1 << (8*LIMB_BYTES*WIDTH**i) for i in range(3))
SLOTS = WIDTH**3


def recover(code):
    # If the bounded coefficient expansion is signed, an unsigned limb >=R/2
    # or a negative total detects it. A valid nonnegative expansion is unique.
    require(0 <= code < (1 << (SLOTS*LIMB_BYTES*8)), 'signed or oversized encoding')
    raw = code.to_bytes(SLOTS*LIMB_BYTES, 'little')
    terms = {}
    for k in range(SLOTS):
        c = int.from_bytes(raw[k*LIMB_BYTES:(k+1)*LIMB_BYTES], 'little')
        if not c:
            continue
        i, j, l = k%WIDTH, (k//WIDTH)%WIDTH, k//(WIDTH*WIDTH)
        require(i+j+l <= 19 and c < RADIX//2, 'negative limb/carry or degree violation')
        terms[i,j,l] = c
    return terms


def parse_certificate(rows):
    table = {}
    for row in rows:
        key = (tuple(row['order']), row['test'])
        require(key not in table,'duplicate row')
        terms = {}
        for i,j,k,c in row['terms']:
            require(all(type(v) is int for v in (i,j,k,c)), 'non-integer entry')
            exp = (i,j,k)
            require(min(exp)>=0 and sum(exp)<=19 and exp not in terms and c>0,'invalid term')
            terms[exp] = c
        table[key] = terms
    return table


def compare(expected, actual):
    require(expected.keys()==actual.keys(),'inconsistent order/test labels')
    for key, ref in expected.items():
        require(ref==actual[key], 'different exponent or coefficient in '+str(key))


def certificate_check(submitted, metadata):
    bounds = numerators((Envelope(1,4),)*3,(0,1,2))
    for b in bounds:
        require(b.degree < WIDTH and b.norm < RADIX//2, 'invalid packing bounds')
    rebuilt, stats = {}, []
    for order in permutations(range(3)):
        bonds = [0]*3
        prev = 1
        for edge in order:
            prev += GAPS[edge]
            bonds[edge] = prev
        codes = numerators(bonds,order)
        for name, code in zip(NAMES,codes):
            terms = recover(code)
            rebuilt[order,name] = terms
            canonical = json.dumps(sorted([*e,c] for e,c in terms.items()),separators=(',',':')).encode()
            lines = ''.join(f'{i},{j},{k}:{v}\n' for (i,j,k),v in sorted(terms.items())).encode()
            stats.append({'author_format_sha256':sha256(lines).hexdigest(),'order':order,'test':name,'nonzero':len(terms),
                          'min':min(terms.values()),'max':max(terms.values()),
                          'degree':max(map(sum,terms)),'canonical_sha256':sha256(canonical).hexdigest()})
    require(len(rebuilt)==30, 'missing row')
    if submitted is not None:
        compare(rebuilt,parse_certificate(submitted))
        actual = {(tuple(r['order']),r['test']):r for r in metadata}
        require(len(metadata)==len(actual)==30, 'wrong number of metadata rows')
        for r in stats:
            src=actual[tuple(r['order']),r['test']]
            require((src['nonzero_terms'],src['min_nonzero'],src['degree'],src['negative'],src['coefficient_sha256'])
                    ==(r['nonzero'],r['min'],r['degree'],0,r['author_format_sha256']), 'metadata mismatch')
    controls = {}
    key = ((0,1,2),NAMES[0])
    src = rebuilt[key]
    exp = max(src,key=lambda e:(sum(e),e))
    removed = src.copy()
    del removed[exp]
    swapped = {(j,i,k):c for (i,j,k),c in src.items()}
    for name, mutated in [('missing_nonconstant_monomial',removed),
                          ('swap_increment_axes_without_relabeling',swapped)]:
        try:
            compare(rebuilt,{**rebuilt,key:mutated})
        except ValueError as e:
            controls[name] = {'rejected':True,'reason':str(e)}
        else:
            raise RuntimeError('mutant unexpectedly accepted')
    controls['missing_nonconstant_monomial']['exponents'] = exp
    controls['missing_nonconstant_monomial']['coefficient'] = src[exp]
    return {'polynomial_envelopes':dict(zip(NAMES,[b.__dict__ for b in bounds])),
            'rows':stats,'positive_coefficients':sum(x['nonzero'] for x in stats),
            'submitted_tables_identical':submitted is not None,'controls':controls}


def heatbath(n, bonds, steps):
    # Build the actual 2^n-state transition kernel from Gibbs conditional odds.
    # Bit i=1 represents spin +1. Each vertex is selected with probability 1/n.
    bonds = [(i,j,F(u)) for i,j,u in bonds]
    neighbors = [[] for _ in range(n)]
    for i,j,u in bonds:
        neighbors[i].append((j,u))
        neighbors[j].append((i,u))
    size = 1<<n
    kernel = []
    for state in range(size):
        row = [F(0)]*size
        for i,nb in enumerate(neighbors):
            odds = prod(u if state & (1<<j) else 1/u for j,u in nb)
            plus = odds/(1+odds)
            row[state | (1<<i)] += plus/n
            row[state & ~(1<<i)] += (1-plus)/n
        require(sum(row)==1 and min(row)>=0,'bad Gibbs row')
        kernel.append([(s,w) for s,w in enumerate(row) if w])
    mass = [F(0)]*size
    mass[-1] = F(1)
    means = []
    for step in range(steps+1):
        means.append(tuple(sum(p if s & (1<<i) else -p for s,p in enumerate(mass)) for i in range(n)))
        if step==steps:
            break
        updated = [F(0)]*size
        for s,row in enumerate(kernel):
            for v,w in row:
                updated[v] += mass[s]*w
        mass = updated
    return means


def reduced_triangle(bonds, steps):
    a,b,c = map(F,bonds)
    e = [[0,a,b],[a,0,c],[b,c,0]]
    q = [[0]*3 for _ in range(3)]
    for i in range(3):
        j,k = [u for u in range(3) if u!=i]
        x,y = e[i][j],e[i][k]
        plus,minus = (x*y-1)/(x*y+1),(x-y)/(x+y)
        q[i][j],q[i][k] = (plus+minus)/2,(plus-minus)/2
    vs = [(F(1),)*3]
    for _ in range(steps):
        vs.append(tuple((2*vs[-1][i]+sum(q[i][j]*vs[-1][j] for j in range(3)))/3 for i in range(3)))
    return vs


def finite_checks():
    edge_list = ((0,1),(0,2),(1,2))
    levels = (1,2,4,16,256)
    full = {}
    for bonds in product(levels,repeat=3):
        e = [(*ij,u) for ij,u in zip(edge_list,bonds)]
        physical = heatbath(3,e,32)
        require(physical==reduced_triangle(bonds,32),'8-state mismatch')
        full[bonds] = physical
    counts = {'decrease':0,'equal':0,'increase':0}
    for bonds, rows in full.items():
        for edge in range(3):
            k=levels.index(bonds[edge])
            if k+1==len(levels):
                continue
            raised=list(bonds)
            raised[edge]=levels[k+1]
            for before,after in zip(rows[1:],full[tuple(raised)][1:]):
                for a,b in zip(before,after):
                    counts['decrease' if b<a else 'increase' if b>a else 'equal']+=1
    require(counts['decrease']==0,'triangle reversal')
    # All zero couplings: selected spin has mean zero after its resampling.
    physical=full[1,1,1][1][0]
    require(physical==F(2,3) and physical!=0,'wrong-clock control failed')
    # Independent three-site path formula, on each zero-edge face and its ties.
    path_checks=0
    for missing,(j,k) in enumerate(edge_list):
        center=3-j-k
        for x,y in product(levels,repeat=2):
            bond=[0]*3
            bond[missing]=1
            for edge,ij in enumerate(edge_list):
                if edge!=missing:bond[edge]=x if j in ij else y
            X,Y=F(x),F(y)
            h=1-4/(X+1/X+Y+1/Y)
            row=(X*Y-1)/(X*Y+1)
            leaf=[(X-1)/(X+1),(Y-1)/(Y+1)]
            bare=[[F(1)]*3]
            for t in range(1,7):
                v=[0]*3
                v[center]=h**(t//2)*(row if t%2 else 1)
                v[j]=leaf[0]*bare[-1][center]
                v[k]=leaf[1]*bare[-1][center]
                bare.append(v)
            from math import comb
            for t in range(7):
                expected=tuple(sum(F(comb(t,r)*2**(t-r),3**t)*bare[r][i] for r in range(t+1)) for i in range(3))
                require(expected==full[tuple(bond)][t], 'positive path control failed')
                path_checks+=1
    def four(u):
        return heatbath(4,[(0,1,65536),(1,2,u),(2,3,256)],3)[3][1]
    old,new=four(256),four(257)
    diff=new-old
    require(diff==F(-551084782863352116544279001252864,5024046751287177307356430310064798377523513),'four-vertex control failed')
    sign_panel = []
    for bonds,expected in [((2,3,16),(-1,1)),((8,2,2),(1,-1)),((1,1,1),(0,0))]:
        order=sorted(range(3),key=lambda i:bonds[i])
        p=bonds[order[0]]*bonds[order[1]]
        first,second,*_ = numerators(bonds,order)
        af=F((p+1)*first-second,2)
        bf=first-af
        require(((af>0)-(af<0),(bf>0)-(bf<0))==expected,'lag sign control failed')
        sign_panel.append({'a_b_c':bonds,'G_squared_A_prime':str(af),'G_squared_B_prime':str(bf)})
    return {'adversarial_lag_signs':sign_panel,'eight_state_panel_triples':len(full),'times_including_initial':33,'adjacent_comparisons':counts,
            'three_vertex_path_vectors_checked':path_checks,'zero_bond_t1_physical':str(physical),
            'wrong_nonlazy_clock_t1':'0','clock_mutant_rejected':True,'four_vertex_path':
            {'vertex':1,'time':3,'old_mean':str(old),'new_mean':str(new),'change':str(diff)}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proof_zip',nargs='?',type=Path)
    args=parser.parse_args()
    submitted=metadata=None
    if args.proof_zip:
        with ZipFile(args.proof_zip) as z:
            submitted=json.loads(z.read('coefficients.json'))
            metadata=json.loads(z.read('polynomial-certificate.json'))
    result={'method':'exact integer Kronecker substitution with original-bond dual derivative',
            'radix_bits':8*LIMB_BYTES,'exponent_base':WIDTH,'certificate':certificate_check(submitted, metadata),
            'finite_controls':finite_checks(),'verdict':'PASS'}
    print(json.dumps(result,indent=2))
