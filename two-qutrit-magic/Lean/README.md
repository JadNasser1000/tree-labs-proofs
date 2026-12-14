# The two-qutrit maximum in Lean

## Result

For a normalized pure state of two qutrits, with the product of the local Weyl operators, the least stabilizer purity is **17/81**. The greatest order-two stabilizer Rényi entropy is **ln(81/17)**. The corresponding product-state maximum is ln 4, giving an increase of 12.6% to one decimal place. This result concerns local dimension 3. It does not establish the formula for every prime, classify all optimizers or predict a speedup in a quantum computer.

The main declarations are in [Native/Final.lean](Native/Final.lean). The file [Native/AuditNative.lean](Native/AuditNative.lean) imports the final theorem in another invocation of Lean. It applies it directly to an arbitrary unit state and checks the two extrema using the original definitions. See [the output](Run/AuditNative.log).

## Verification steps

1. [Base](Native/Base.lean) encodes multiplicities in base 11. It proves that two degree-ten words with the same code have the same multiplicities.
2. [RoutesProof](Native/RoutesProof.lean) proves that the computed assignments realize the required moments. The affine witnesses, representative lookups, color classes and compressed objective lists are checked. A bad lookup cannot justify a moment merely by appearing in a file.
3. [ExpandProof](Native/ExpandProof.lean) and [MatrixProof](Native/MatrixProof.lean) prove the packed Fourier expansion agrees with the mathematical expansion. Sorting and grouping preserve the weighted sums.
4. [ColProof](Native/ColProof.lean) relates the triangle of indices to the actual products and proves the supplied columns agree with the square expansion when the checks pass. [ColumnsAll](Native/ColumnsAll.lean) combines 12 disjoint ranges covering every one of the 378 squares. The supplied targets and indices serve as witnesses. Their correctness is checked inside the proof. A separate negative control in [Control](Native/Control.lean) verifies that substituting an invalid first target fails the check.
5. [Link](Native/Link.lean) proves the implication from the optimized finite checks to the original unrestricted inequality. [Join](Native/Join.lean) supplies the inputs, [Val](Native/Val.lean) verifies the actual weighted integer identity and [Final](Native/Final.lean) combines the results with the previously proved attaining state.

## What is trusted

The final theorem is closed. It has no certificate hypothesis, placeholder, or user-declared axiom. It uses Lean 4.24.0's **native_decide** for the large finite computations. The [Lean documentation](https://lean-lang.org/doc/api/Init/Tactics.html) describes the added trust in compiled evaluation. The final axiom report includes `Lean.ofReduceBool` and `Lean.trustCompiler` in addition to `propext`, `Classical.choice` and `Quot.sound`. A kernel-only replay of the full calculation remains outside this package. The general soundness theorem `Q6.sound` and the separate entanglement advantage `R3.Magic.example_beats_all_products` use only the three usual axioms.

The optional shared libraries compiled in the script are built solely from the supplied Lean sources using Lean's own C backend. No custom C implementation or imported C++ verifier is used by these proofs. This was a computational verification. No peer review, publication or priority determination is claimed.

## Replay

Use a fresh extraction on 64-bit Linux with Bash, GNU coreutils, Git, gzip, and elan with Lean 4.24.0 and leanc. Use a filesystem with room for mathlib and several GB of generated tables and compiled modules. The cloud run used four CPU cores and a 16 GiB memory limit. The native computations are substantial. The following commands check the archive's file manifest, fetch the pinned dependencies and run the project.

```bash
sha256sum -c CONTENTS.sha256
bash prepare.sh
bash verify.sh
```

If the pinned mathlib dependencies are already present, skip preparation. Set `JOBS=1` for sequential column checks. The default is three simultaneous checks. Set `SHARED=0` to omit the two project shared libraries and use the slower built-in evaluator. That setting still uses native_decide. The recorded run used the shared libraries.

On 14 December 2026, a fresh build with pinned dependencies already cached passed the entire [verification script](verify.sh) in 36 minutes 41 seconds with JOBS=4. See [the final integer check](Run/Val.log) and [axiom report](Run/AuditNative.log). The original proof sources and data here match that build. Running the script writes fresh logs to Native/Recheck/.

### Optional checks of the paper's notation and the trusted computations

The [convention check](Native/ConventionReview.lean) rewrites the incoming-index shift and clock formula from the paper. [TrustBoundary](Native/TrustBoundary.lean) derives the exact result given explicit finite checks. [TrustClosed](Native/TrustClosed.lean) supplies all those checks. To repeat these after verify.sh, from this folder run

```bash
lake env bash -c 'export LEAN_PATH="$PWD/Native:$LEAN_PATH"
lean -DwarningAsError=true Native/ConventionReview.lean &&
lean -DwarningAsError=true -R Native -o Native/TrustBoundary.olean Native/TrustBoundary.lean &&
lean -DwarningAsError=true -R Native Native/TrustClosed.lean'
```

The [conditional theorem](Run/TrustBoundary.log) uses the three standard axioms. The [unconditional result](Run/TrustClosed.log) also uses compiled evaluation.
