# Kirkwood–Dirac positivity for the Fourier pair on second-countable locally compact abelian groups: the real-span equality and the chain condition on compact open subgroups

Jad Nasser

The paper gives independent proofs of Spriet’s real-span equality (11) and the sufficiency direction of (12), a written finite-section criterion, and explicit constructions for the converse. It credits Zixuan He’s overlapping proofs and the earlier finite-group classification. The Lean development checks Theorems A, B and D.

[Proof write-up](PROOF.md) · [Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Related original paper](https://arxiv.org/abs/2507.23628v3)

## Formal statements

- [Spriet.equation11 and Spriet.Compact12.equation12_explicit](lean/IndependentAudit.lean)

## Reproduce the proof

Install [Lean via elan](https://lean-lang.org/install/). The included toolchain and manifest pin the compiler and dependencies.

From the lean directory:

```sh
lake exe cache get
lake --fail-level=warning build Spriet +Compact12.SourceStatement +Converse.Equation12
lake env lean -DwarningAsError=true IndependentAudit.lean
```

The exact Python and C++ checks in `checks/` give finite examples. The full finite-section equivalence (Theorem C) is proved in the manuscript. [Overlapping independent work by Zixuan He](https://doi.org/10.5281/zenodo.24798601).

The paper and its LaTeX source are © 2026 Jad Nasser, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof code is MIT-licensed. Adapted third-party modules retain their original notices.
