# Exact gap slopes for the spinning Virasoro modular bootstrap at large central charge

Jad Nasser

Two restricted families of spinning modular-bootstrap tests have the same limiting reciprocal slope as the spinless problem. The results cover continuous spin and rational cusps in the specified period regimes, including fixed cutoffs and the stated logarithmically growing cutoffs. The unrestricted integer-spin optimum remains open.

[Proof write-up](PROOF.md) · [Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Related original paper](https://arxiv.org/abs/1608.06241)

## Formal statements

- [ModularTwelve.main_CS and ModularTwelve.allcusp](lean/TrialEndpoint.lean)
- [ModularTwelve.cusp_slope_of_period_alternatives](lean/PeriodSlope.lean)

## Reproduce the proof

Install [Lean via elan](https://lean-lang.org/install/). The included toolchain and manifest pin the compiler and dependencies.

From the lean directory:

```sh
lake exe cache get
lake env python3 verify.py
```

The source manifest records the compilation order. The checker replays all 149 modules and audits 428 named statements, including the period-alternatives corollary.

The paper and its LaTeX source are © 2026 Jad Nasser, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof code is MIT-licensed. Adapted third-party modules retain their original notices.
