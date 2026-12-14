"""Direct check in Z[t]/(t^6+t^3+1), independent of the large contraction."""
from itertools import product, combinations_with_replacement
import gzip
from pathlib import Path
from collections import Counter
pts=list(product(range(3),repeat=2))
E={(x,y):2*(x**3-3*x*y*y)%9 for x,y in pts}
def zero(c):
    return all(c[k]==c[k+3]==c[k+6] for k in range(3))
vals=Counter()
for a,b,s,t in product(range(3),repeat=4):
    ex=[(E[x,y]-E[(x+a)%3,(y+b)%3]+3*(s*x+t*y))%9 for x,y in pts]
    c=Counter((u-v)%9 for u,v in product(ex,repeat=2))
    norm=c[0]-c[6]
    c[0]-=norm
    assert zero(c)
    vals[norm]+=1
assert vals=={81:1,0:8,9:72}
assert 81*sum(n*m*m for m,n in vals.items())==17*(9**5)
print(vals)
def signature(m):
    return tuple(sum(f)%3 for f in zip(*[(x,y,x*x,y*y,x*y) for x,y in m]))
ms=sorted(combinations_with_replacement(pts,5),key=lambda m:tuple(reversed(m)))
degrees=[(signature(m),sum(E[x] for x in m)%9) for m in ms]
exps=[(m-n)%9 for a,m in degrees for b,n in degrees if a==b]
assert len(exps)==8487
path=Path(__file__).resolve().parent.parent/'Exact'
with gzip.open(path/'squares.txt.gz') as cert:
    count=0
    for line in cert:
        c=Counter()
        for v,e in zip(map(int,line.split()),exps,strict=True):
            c[e]+=v
        assert zero(c)
        count+=1
assert count==378
print('At the sharp state all',count,'squares vanish.')
