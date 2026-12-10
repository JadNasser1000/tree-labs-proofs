# The even-girth clause of the Perarnau–Perkins conjecture is false

Jad Nasser

[Full manuscript](paper/main.pdf) · [Original question](https://arxiv.org/abs/1611.01474) · [Build instructions](README.md#reproduce-the-proof)

Two degree-ten Moore graphs of girth six each have 182 vertices. The conjectured extremality would force the two graphs to have the same number of independent sets. Their counts already disagree modulo 13.

In each graph a symmetry of order 13 acts on the independent sets. Every orbit has size 1 or 13, so the total modulo 13 equals the number of fixed sets modulo 13. A fixed set is a union of vertex orbits. Counting compatible unions in the two quotient graphs yields 255 and 279 fixed sets respectively. Their remainders are 8 and 6. This proves the original counts differ without enumerating all independent sets. [Exact counting script](checks/verify_moore.py)

## Lean statements

- [Moore.perarnau_perkins_counterexample](lean/Moore.lean)
