# The exact maximum of stabilizer Rényi-2 entropy for two qutrits

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Exact verifier](Exact/verifier.cpp) · [Verification results](Logs/exact.log)

## Theorem

Let $V=\mathbb F_3^2$ and $W_{a,b}e_x=\exp(2\pi i b\cdot x/3)e_{x+a}$. For **every** unit vector $z$ of two qutrits, including entangled states,

$$
f(z)=\frac{1}{9}\sum_{a,b\in V}|z^*W_{a,b}z|^4 \ge \frac{17}{81}.
$$

A state with entries $z_{s,t}=\exp(2\pi i(s^3-3st^2)/9)/3$ attains the bound. Thus the maximum of $M_2=-\ln f$ is $\ln(81/17)$. The operator set is the tensor product of local qutrit Weyl systems, with the identity included.

This establishes the $p=3$ case of [Knipfer, Roman, Matcheva and Matchev, Eq. (59)](https://arxiv.org/abs/2607.07197v1). Those authors reported the value and evaluated optimizing candidates. [Damski and coauthors](https://arxiv.org/abs/2603.15550v2) give the overlap construction. [Xiang](https://doi.org/10.5281/zenodo.25008375) certified the lower bound $40613/200000$. The result here proves the global bound, with no claim of uniqueness or of a solution for all primes.

## How the proof works

1. Fix an arbitrary input. Average over the finite projective group in Lemma 3 of the paper. Its transformations preserve purity. After imposing the diagonal phase and affine symmetries and conjugation, 10,328 real coordinates describe its degree-ten moments on each side.
2. Let $y$ be those moments. The integer coefficient columns $I,H,C_k$ evaluate to $1,f(z),\mathbb E|S_k|^2$ respectively when paired with $y$. Each $S_k$ has 8,487 coefficients. Four partial Fourier substitutions give $Ay=Dy$ with $D=472392$.
3. The supplied verifier constructs these columns and matrix from scratch. With the supplied positive integers $q,w_1,\dots,w_{378}$, it computes $r=q(81H-17I)-\sum_k w_k C_k$ and verifies

$$
\big[18(A^T)^2+3D A^T-D^2\mathrm{Id}\big]r=0.
$$

4. Taking the scalar product with $y$ gives $20D^2r^Ty=0$. Hence $81f(z)-17=\sum_k(w_k/q)\mathbb E|S_k|^2\ge0$. The computation tests an identity of integers, with no floating-point tolerance and no numerical optimization in the proof.
5. At the explicit state the 81 squared overlaps consist of one 1, eight zeros and 72 copies of $1/9$. The sum of their squares divided by nine is exactly $17/81$.

## Reproduce the proof computation

On x86-64 Linux, install GNU C++17 with the undefined-behavior sanitizer, GMP including its C++ headers, Bash, coreutils and gzip. From this directory run

```bash
sha256sum -c MANIFEST.sha256
(cd Exact && sha256sum -c SHA256SUMS && bash verify.sh)
```

Require zero exit status for both commands and the final line

```text
PASS. All 10328 projected residuals vanish exactly.
```

Allow several minutes and at least 2 GiB of available RAM. [The wrapper](Exact/verify.sh) compiles with assertions and undefined-behavior checks enabled. It streams the decompressed rows to the verifier. To use the paper's uncompressed procedure instead, run `gzip -dc squares.txt.gz > squares.txt` inside `Exact` after checking the hashes. The uncompressed rows have SHA-256 `d380e6d0fca72272ca717a7aedbfa43aaccd51f615f43e9722cb2e96e825c175`.

The optional [cyclotomic check](Reviews/checksharp.py) uses the Python 3.11 standard library. Run with assertions enabled.

```bash
python3 Reviews/checksharp.py
```

It checks twice the displayed phase exponent. This state equals $\omega^s\overline{z_{s,t}}$ because $s^3-3st^2\equiv s\pmod 3$. Both phases were checked separately in the [coefficient audit](Logs/coeff.log).

## Complete Lean proof

The theorem [qutrit_bound](Lean/Native/Final.lean) covers every normalized pure state of two qutrits. Its only input about the state is unit norm. The theorems qutrit_minimum and qutrit_maximum prove the extrema are attained. [ConventionReview](Lean/Native/ConventionReview.lean) checks the exact operator convention used above.

[Q6.sound](Lean/Native/Link.lean) derives the inequality from explicit checks. Lean verifies the concrete inputs, [all 378 columns](Lean/Native/ColumnsAll.lean) and the [weighted identity](Lean/Native/Val.lean). The final theorem has no certificate premise. The large computations use Lean 4.24.0 native_decide, which trusts the compiler. The [axiom report](Lean/Run/AuditNative.log) includes Lean.ofReduceBool and Lean.trustCompiler. The separate C++ calculation provides an additional check.

[Build instructions](Lean/README.md) · [Exact calculation](Lean/Run/Val.log) · [Paper convention](Lean/Run/ConventionReview.log)

## Replay evidence

A clean verification on 14 December 2026 used GNU C++ 14.2 with GMP and Lean 4.24.0. [Exact replay](Logs/exact.log) contains the verifier output and timing, with temporary paths omitted. [Attainment](Logs/sharp.log), [alternate construction](Logs/alternate.log), [ordered multiplication](Logs/coeff.log), and [transpose and mutation controls](Logs/relation.log) record additional tests. The additional comparisons are diagnostics. The proof computation requires only the four files listed in [the exact manifest](Exact/SHA256SUMS).

OpenAI Codex assisted with the search, derivation, implementation, formalization, checks and writing. The manuscript contains the full disclosure.
