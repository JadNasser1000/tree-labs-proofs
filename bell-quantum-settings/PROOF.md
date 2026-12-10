# How many settings can Bob need?

Jad Nasser

[Full manuscript](paper/main.pdf) · [Original question](https://arxiv.org/abs/2611.37893v1) · [Build instructions](README.md#reproduce-the-proof)

Quantum correlations attain the cutoff $K=A^X-X(A-1)$, where Alice has $X$ settings and $A$ outcomes. In particular, when Alice has three binary settings, there are quantum data that require five settings on Bob’s side to reveal nonlocality. Removing any one of those five settings leaves correlations that admit a local model.

The construction starts from the two families of Bell inequalities given by Zambrini Cruzeiro and Gisin. For each family a two-qubit strategy gives a violation of $1/5$ in the original normalization. Mixing this strategy with a local behavior preserves a violation while moving every single-setting deletion into the corresponding local polytope. The paper carries this argument through for all the finite alphabets in the question. The five-setting example includes exact rational certificates for each deletion. [Example and certificates](checks/)

## Lean statements

- [BellCutoff.quantum_setting_cutoff](lean/BellCutoff/Universal.lean)
