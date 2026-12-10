# Two six-party holographic entropy rays with no weighted-tree realization, even with repeated boundary labels

Jad Nasser

No finite weighted tree realizes either ray #111 or ray #207 of the He–Hubeny–Rota catalogue, even when boundary labels repeat. For the equal-weight ring with one terminal per label, a tree is impossible at every size from seven labels onward. The known six-label realization makes the threshold sharp.

[Proof write-up](PROOF.md) · [Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Related original paper](https://arxiv.org/abs/2412.15364)

## Formal statements

- [Ray111.no_tree_ray111](lean-111/Ray111.lean)
- [RingObs.no_tree_ring and RingObs.no_tree_ray207](lean-ring/RingObstruction.lean)

## Reproduce the proof

Install [Lean via elan](https://lean-lang.org/install/). The included toolchain and manifest pin the compiler and dependencies.

From the lean-111 directory:

```sh
lake exe cache get
lake --fail-level=warning build
lake env lean -DwarningAsError=true Audit.lean
```

From the lean-ring directory:

```sh
lake exe cache get
lake --fail-level=warning build
lake env lean -DwarningAsError=true Audit.lean
```

The two Lean projects contain the catalogue-row and minimum-cut proofs. To check the catalogue input against the external data, follow the pinned download and SHA-256 in the included [ray 111 workflow](../.github/workflows/ray111.yml) and [ring workflow](../.github/workflows/ring.yml).

The paper and its LaTeX source are © 2026 Jad Nasser, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof code is MIT-licensed. Adapted third-party modules retain their original notices.
