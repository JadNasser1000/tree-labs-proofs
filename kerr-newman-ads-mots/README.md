# A Unified Elementary Proof of the Kerr–Newman–(A)dS Area–Angular Momentum–Charge Inequality and Rigidity for All Λ

Jad Nasser

The sharp area, angular momentum and charge inequality holds for smooth axisymmetric past-null-stable spherical marginally outer trapped surfaces in four-dimensional Einstein–Maxwell gravity under the stated matter and area conditions. The chartwise Lean development proves the inequality and companion charge bound. The paper also proves a rigidity statement and gives a local shear counterexample.

[Proof write-up](PROOF.md) · [Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Related original paper](https://arxiv.org/abs/1402.5198v1)

## Formal statements

- [KerrNewmanAdSMOTS.SphereOrbits.hennig_negative_lambda](lean/KerrNewmanAdSMOTS/Hennig.lean)
- [Treelabs.ShearCounterexample.shear_counterexample](shear-counterexample/ShearCounterexample.lean)

## Reproduce the proof

Install [Lean via elan](https://lean-lang.org/install/). The included toolchain and manifest pin the compiler and dependencies.

From the lean directory:

```sh
lake exe cache get
lake --fail-level=warning build
lake env lean -DwarningAsError=true KerrNewmanAdSMOTS/Audit.lean
```

From the shear-counterexample directory:

```sh
lake exe cache get
lake env python3 verify.py
```

The symbolic checks in `scripts/` use NumPy, SciPy, SymPy and mpmath. Run each of the three Python scripts from this paper’s directory.

The paper and its LaTeX source are © 2026 Jad Nasser, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof code is MIT-licensed. Adapted third-party modules retain their original notices.
