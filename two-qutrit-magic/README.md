# How much magic can two qutrits have?

A qutrit is a quantum system with three levels. For two pure qutrits prepared separately, the largest order-two stabilizer Rényi entropy is ln 4. Entangled states can reach ln(81/17), about 12.6% higher. This paper proves that no pure two-qutrit state exceeds that value under the product Weyl convention. The percentage compares entropy maxima. It does not predict how much faster a computer will run.

[Paper](paper/main.pdf) · [Proof](PROOF.md) · [Lean theorem](Lean/Native/Final.lean) · [Lean reproduction](Lean/README.md)

## Reproduce the checks

From this directory on Linux, check the manifest and run the standalone exact calculation. See [requirements](PROOF.md#reproduce-the-proof-computation).

```bash
sha256sum -c MANIFEST.sha256
(cd Exact && sha256sum -c SHA256SUMS && bash verify.sh)
```

To rebuild the formal proof, install elan and follow the [Lean instructions](Lean/README.md).

```bash
cd Lean
bash prepare.sh
bash verify.sh
```

The full proof uses native_decide for large finite calculations, which adds Lean's compiler to the trusted components. See [the dependency report](Lean/Run/AuditNative.log).

This proves the two-qutrit case of [Eq. (59)](https://arxiv.org/pdf/2607.07197#page=27). Knipfer and colleagues reported the value. The global bound is the result proved here.
