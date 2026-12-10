# Bond monotonicity of finite-time magnetization for heat-bath dynamics on the Ising triangle

Jad Nasser

Starting from the all-plus configuration in the zero-field Ising heat-bath chain on a triangle, every single-site magnetization is nondecreasing in each ferromagnetic coupling at every finite step. This answers the triangle question in Remark 2 of Shirai.

[Proof write-up](PROOF.md) · [Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Related original paper](https://doi.org/10.3792/pjaa.86.33)

## Formal statements

- [Shirai.ising_triangle_magnetization](lean/Shirai/Triangle.lean)

## Reproduce the proof

Install [Lean via elan](https://lean-lang.org/install/). The included toolchain and manifest pin the compiler and dependencies.

From the lean directory:

```sh
lake exe cache get
lake --fail-level=warning build
lake env lean -DwarningAsError=true Audit.lean
```

The separate integer-arithmetic checker runs with `python3 -I -B checks/independent_verify.py` from this paper’s directory.

The paper and its LaTeX source are © 2026 Jad Nasser, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof code is MIT-licensed. Adapted third-party modules retain their original notices.
