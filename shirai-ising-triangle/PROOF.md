# Bond monotonicity on Shirai’s Ising triangle

Jad Nasser

[Full manuscript](paper/main.pdf) · [Original question](https://doi.org/10.3792/pjaa.86.33) · [Build instructions](README.md#reproduce-the-proof)

Start the zero-field ferromagnetic Ising model on a triangle with all three spins up. At each discrete step choose one site uniformly and resample its spin by the heat-bath rule. At every finite step, strengthening any one coupling makes the probability of spin-up at each site stay the same or increase. Shirai asked about this triangle case in Remark 2 after proving the corresponding result for the three-vertex path.

The proof reduces the eight-state transition rule to a three-dimensional recursion for the expected spins and a binomial mixture. A Cayley–Hamilton recurrence bounds the terms needed to compare two couplings. The remaining sign conditions reduce to five polynomial certificates with nonnegative coefficients after denominators are cleared. The Lean theorem returns to the explicit chain. [Independent arithmetic check](checks/independent_verify.py)

## Lean statements

- [Shirai.ising_triangle_magnetization](lean/Shirai/Triangle.lean)
