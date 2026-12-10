# Quantum correlations attaining the sharp Bob-setting cutoff

Jad Nasser

Quantum correlations attain the setting cutoff of Zambrini Cruzeiro and Gisin for every finite number of Alice settings and of outcomes on either side. The full quantum behavior is nonlocal, yet removing any one Bob setting leaves a local behavior. The paper gives explicit qubit strategies, and the supplement includes a rational five-setting witness and a general Lean proof.

[Proof write-up](PROOF.md) · [Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Related original paper](https://arxiv.org/abs/2611.37893v1)

## Formal statements

- [BellCutoff.quantum_setting_cutoff](lean/BellCutoff/Universal.lean)

## Reproduce the proof

Install [Lean via elan](https://lean-lang.org/install/). The included toolchain and manifest pin the compiler and dependencies.

From the lean directory:

```sh
lake exe cache get
lake --fail-level=warning build
```

Run `python3 -I -B checks/verify_witness.py` to reproduce the exact rational example and the five deletion certificates. The JSON file next to the script supplies the local mixtures.

The paper and its LaTeX source are © 2026 Jad Nasser, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof code is MIT-licensed. Adapted third-party modules retain their original notices.
