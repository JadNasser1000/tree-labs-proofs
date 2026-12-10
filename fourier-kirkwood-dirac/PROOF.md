# When do mixtures of pure KD-positive states suffice?

Jad Nasser

[Full manuscript](paper/main.pdf) · [Original question](https://arxiv.org/abs/2507.23628v3) · [Build instructions](README.md#reproduce-the-proof)

For the position–Fourier pair on a Hausdorff second-countable locally compact abelian group, two approximation questions have different answers.

**Equation (11).** Real coefficients of either sign are allowed. The real span of pure KD-positive projectors is dense, in Hilbert–Schmidt norm, in the self-adjoint Hilbert–Schmidt operators with real KD distribution.

**Equation (12).** With nonnegative coefficients summing to one, every KD-positive state is a trace-norm limit of such mixtures exactly when the compact open subgroups are totally ordered by inclusion. If two subgroups are incomparable, the proof constructs a state outside the closed convex hull. The paper analyzes finite sections and gives explicit separating witnesses on prime-pair sections, using the known witness on the Klein four-group.

The Lean project checks the real-span equality, the sufficiency statement and its converse. The manuscript gives the finite-section equivalence. It credits the earlier finite classification and Zixuan He’s overlapping work. [He’s preprint](https://doi.org/10.5281/zenodo.24798601)

## Lean statements

- [Spriet.equation11 and Spriet.Compact12.equation12_explicit](lean/IndependentAudit.lean)
