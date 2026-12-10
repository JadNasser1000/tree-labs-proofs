# Two Moore graphs with different numbers of independent sets

Jad Nasser

Two degree-ten Moore graphs of girth six have 182 vertices each and unequal independent-set counts modulo 13. This contradicts the universal even-girth assertion of Conjecture 1 of Perarnau and Perkins. A symmetry calculation determines the residues without computing either total.

[Proof write-up](PROOF.md) · [Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Related original paper](https://arxiv.org/abs/1611.01474)

## Formal statements

- [Moore.perarnau_perkins_counterexample](lean/Moore.lean)

## Reproduce the proof

Install [Lean via elan](https://lean-lang.org/install/). The included toolchain and manifest pin the compiler and dependencies.

From the lean directory:

```sh
lake exe cache get
lake --fail-level=warning build
```

Run `python3 -I -B checks/verify_moore.py` to reconstruct both incidence tables and check the fixed-set counts. Python’s standard library suffices. The optional catalogue check is documented in the script.

The paper and its LaTeX source are © 2026 Jad Nasser, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof code is MIT-licensed. Adapted third-party modules retain their original notices.
