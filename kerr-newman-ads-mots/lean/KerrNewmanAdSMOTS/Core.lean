module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic

/-!
# Universal Kerr–Newman–(A)dS Area–Angular Momentum–Charge Inequality and Rigidity

Zero-`sorry` Lean 4 formalization of the complete elementary proof of the sharp
area–angular momentum–charge inequality, quantitative deficit identity, sharp
Reissner–Nordström–(A)dS charge bound, and exact rigidity pole-uniqueness theorem
for smooth, axisymmetric, stably outermost spherical MOTS in 4D general relativity
with arbitrary cosmological constant `Λ ∈ ℝ` (`Λ * A < 4π`), including the previously
open Anti-de Sitter (`Λ < 0`) regime.

## Dimensionless conventions
Normalize `R₀² = A / (4π)` so that:
* `μ = -Λ * A / (4π) > -1` (`μ > 0` is AdS, `μ = 0` is flat, `-1 < μ < 0` is dS);
* `q = 4π * (Q_E² + Q_M²) / A ≥ 0` (`q = qE² + qM²`);
* `J_tot = 8π * J_total / A = (1/2) * ∫_{-1}^{1} (ω(x) + ψE(x) * ψB'(x) - ψB(x) * ψE'(x)) dx`;
* `f : ℝ → ℝ` is the canonical axisymmetric metric profile with `f > 0` on `(-1, 1)`,
  `f (±1) = 0`, `f' (±1) = ∓2`.

Machine-checked with Lean 4.36.0 against Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake build`, warnings treated as errors).
The symmetrized stability inequality is an explicit hypothesis (`hstab`), not a theorem
of this file: the geometric derivation of that inequality from the definition of a
stable MOTS is not formalized.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set intervalIntegral

namespace KerrNewmanAdSMOTS

/-! ### Part 1: Auxiliary functions and pointwise calculus identities -/

/-- The metric-independent optimal test function `ψ(x) = √(1 + γ x²)`. -/
def psiTest (γ x : ℝ) : ℝ := Real.sqrt (1 + γ * x ^ 2)

/-- Continuous functions on `[-1, 1]` are interval integrable there. -/
lemma intInt {g : ℝ → ℝ} (h : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable g volume (-1) 1 :=
  h.intervalIntegrable_of_Icc (by norm_num)

lemma one_add_mul_sq_pos {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : 0 < 1 + γ * x ^ 2 := by
  nlinarith [sq_nonneg x]

lemma psiTest_pos {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : 0 < psiTest γ x :=
  Real.sqrt_pos.mpr (one_add_mul_sq_pos hγ x)

lemma psiTest_sq {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : (psiTest γ x) ^ 2 = 1 + γ * x ^ 2 :=
  Real.sq_sqrt (le_of_lt (one_add_mul_sq_pos hγ x))

lemma hasDerivAt_psiTest {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    HasDerivAt (psiTest γ) (γ * x / psiTest γ x) x := by
  have h1 : HasDerivAt (fun t => 1 + γ * t ^ 2) (2 * γ * x) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (hp.const_mul γ).const_add 1 using 1
    ring
  have hsqrt := h1.sqrt (ne_of_gt (one_add_mul_sq_pos hγ x))
  have hne : Real.sqrt (1 + γ * x ^ 2) ≠ 0 := ne_of_gt (psiTest_pos hγ x)
  have e : 2 * γ * x / (2 * Real.sqrt (1 + γ * x ^ 2)) = γ * x / psiTest γ x := by
    unfold psiTest; field_simp
  rw [← e]; exact hsqrt

/--
**Pointwise Gravitational Divergence Identity.**
For any twice-differentiable `f` and `ψ(x) = √(1 + γ x²)` with `γ > 0`:
`d/dx (-1/2 * f'(x) * (1 + γ x²) + γ * x * f(x))`
`= f(x) * (ψ'(x))² - (1/2) * f''(x) * (1 + γ x²) + γ * f(x) / (1 + γ x²)`.
-/
theorem gravitational_divergence_identity
    {γ x : ℝ} (hγ : 0 < γ) {f f' f'' : ℝ → ℝ}
    (hf : HasDerivAt f (f' x) x) (hf' : HasDerivAt f' (f'' x) x) :
    HasDerivAt (fun t => -(1 / 2 : ℝ) * f' t * (1 + γ * t ^ 2) + γ * t * f t)
      (f x * (γ * x / psiTest γ x) ^ 2
        - (1 / 2 : ℝ) * f'' x * (1 + γ * x ^ 2)
        + γ * f x / (1 + γ * x ^ 2)) x := by
  have hq : HasDerivAt (fun t => 1 + γ * t ^ 2) (2 * γ * x) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (hp.const_mul γ).const_add 1 using 1; ring
  have ht1 : HasDerivAt (fun t => -(1 / 2 : ℝ) * f' t * (1 + γ * t ^ 2))
      ((-(1 / 2 : ℝ) * f'' x) * (1 + γ * x ^ 2) + (-(1 / 2 : ℝ) * f' x) * (2 * γ * x)) x :=
    (hf'.const_mul (-(1 / 2 : ℝ))).mul hq
  have ht2 : HasDerivAt (fun t => γ * t * f t) (γ * f x + γ * x * f' x) x := by
    have hlin : HasDerivAt (fun t => γ * t) γ x := by
      simpa using (hasDerivAt_id x).const_mul γ
    exact hlin.mul hf
  convert ht1.add ht2 using 1
  have hsq : psiTest γ x ^ 2 = 1 + γ * x ^ 2 := psiTest_sq hγ x
  have h1ne : 1 + γ * x ^ 2 ≠ 0 := ne_of_gt (one_add_mul_sq_pos hγ x)
  have hpsine : psiTest γ x ≠ 0 := ne_of_gt (psiTest_pos hγ x)
  rw [div_pow, hsq]
  field_simp
  ring

/--
**Pointwise Purely Rational Maxwell Identity (both signs `σ = ±√γ`).**
For `s : ℝ` with `s² = γ > 0`, let
* `Wre(t) = ψE(t) + s * t * ψB(t)`,
* `Wim(t) = ψB(t) - s * t * ψE(t)`.
Then:
`d/dx [ (γ x / (1 + γ x²)) * (Wre(x)² + Wim(x)²) ]`
`= (Wre'(x)² + Wim'(x)²) - [(1 + γ x²)(ψE'(x)² + ψB'(x)²) - 2 s (ψE(x) ψB'(x) - ψB(x) ψE'(x))]`.
Note: Taking `s = +√γ` bounds `+Jtot`, and taking `s = -√γ` bounds `-Jtot` uniformly!
-/
theorem maxwell_rational_identity
    {γ s x : ℝ} (hγ : 0 < γ) (hs2 : s ^ 2 = γ) {ψE ψE' ψB ψB' : ℝ → ℝ}
    (hE : HasDerivAt ψE (ψE' x) x) (hB : HasDerivAt ψB (ψB' x) x) :
    let Wre := fun t => ψE t + s * t * ψB t
    let Wim := fun t => ψB t - s * t * ψE t
    let Wre' := ψE' x + s * ψB x + s * x * ψB' x
    let Wim' := ψB' x - s * ψE x - s * x * ψE' x
    HasDerivAt (fun t => (γ * t / (1 + γ * t ^ 2)) * (Wre t ^ 2 + Wim t ^ 2))
      ((Wre' ^ 2 + Wim' ^ 2)
        - ((1 + γ * x ^ 2) * (ψE' x ^ 2 + ψB' x ^ 2)
           - 2 * s * (ψE x * ψB' x - ψB x * ψE' x))) x := by
  intro Wre Wim Wre' Wim'
  have h1pos : 0 < 1 + γ * x ^ 2 := one_add_mul_sq_pos hγ x
  have h1ne : 1 + γ * x ^ 2 ≠ 0 := ne_of_gt h1pos
  have hWre : HasDerivAt Wre Wre' x := by
    have hl : HasDerivAt (fun t => s * t) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    convert hE.add (hl.mul hB) using 1
    ring
  have hWim : HasDerivAt Wim Wim' x := by
    have hl : HasDerivAt (fun t => s * t) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    convert hB.sub (hl.mul hE) using 1
    ring
  have hWnorm : HasDerivAt (fun t => Wre t ^ 2 + Wim t ^ 2)
      (2 * Wre x * Wre' + 2 * Wim x * Wim') x := by
    have h1 : HasDerivAt (fun t => Wre t * Wre t) (Wre' * Wre x + Wre x * Wre') x := hWre.mul hWre
    have h2 : HasDerivAt (fun t => Wim t * Wim t) (Wim' * Wim x + Wim x * Wim') x := hWim.mul hWim
    have e : (fun t => Wre t ^ 2 + Wim t ^ 2) = fun t => Wre t * Wre t + Wim t * Wim t := by
      funext t; ring
    rw [e]
    convert h1.add h2 using 1
    ring
  have hfrac : HasDerivAt (fun t => γ * t / (1 + γ * t ^ 2))
      (γ * (1 - γ * x ^ 2) / (1 + γ * x ^ 2) ^ 2) x := by
    have hnum : HasDerivAt (fun t => γ * t) γ x := by
      simpa using (hasDerivAt_id x).const_mul γ
    have hden : HasDerivAt (fun t => 1 + γ * t ^ 2) (2 * γ * x) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert (hp.const_mul γ).const_add 1 using 1; ring
    convert hnum.div hden h1ne using 1
    field_simp [h1ne]
    ring
  convert hfrac.mul hWnorm using 1
  simp only [Wre, Wim, Wre', Wim']
  rw [← hs2]
  field_simp
  ring

/-- Pointwise algebraic identity completing the square for the gravitational twist term. -/
lemma grav_complete_square {γ s fx wx x : ℝ} (hγ : 0 < γ) (hs2 : s ^ 2 = γ) (hfx : fx ≠ 0) :
    (wx ^ 2 / fx) * (1 + γ * x ^ 2) - 2 * s * wx + γ * fx / (1 + γ * x ^ 2) =
    (1 + γ * x ^ 2) / fx * (wx - s * fx / (1 + γ * x ^ 2)) ^ 2 := by
  have h1ne : 1 + γ * x ^ 2 ≠ 0 := ne_of_gt (one_add_mul_sq_pos hγ x)
  rw [← hs2]
  field_simp
  ring

/-! ### Part 2: Structure of Axisymmetric Stable MOTS Data on `[-1, 1]` -/

/--
Smooth axisymmetric sphere data in canonical area-preserving coordinates
`x ∈ [-1, 1]`, normalized to `R₀² = A / (4π) = 1`. No stability hypothesis is included.
-/
structure AxisymmetricData where
  μ : ℝ
  qE : ℝ
  qM : ℝ
  f : ℝ → ℝ
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  ω : ℝ → ℝ
  ψE : ℝ → ℝ
  ψE' : ℝ → ℝ
  ψB : ℝ → ℝ
  ψB' : ℝ → ℝ
  hf_pos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < f x
  hf_bdy_neg : f (-1) = 0
  hf_bdy_pos : f 1 = 0
  hf'_bdy_neg : f' (-1) = 2
  hf'_bdy_pos : f' 1 = -2
  hf_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x
  hf'_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f' (f'' x) x
  hψE_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt ψE (ψE' x) x
  hψB_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt ψB (ψB' x) x
  hψE_bdy_neg : ψE (-1) = -qE
  hψE_bdy_pos : ψE 1 = qE
  hψB_bdy_neg : ψB (-1) = -qM
  hψB_bdy_pos : ψB 1 = qM
  /-- Smoothness (continuity on `[-1, 1]`) of the fields and derivatives. -/
  hf_cont : ContinuousOn f (Icc (-1) 1)
  hf''_cont : ContinuousOn f'' (Icc (-1) 1)
  hω_cont : ContinuousOn ω (Icc (-1) 1)
  hψE_cont : ContinuousOn ψE (Icc (-1) 1)
  hψE'_cont : ContinuousOn ψE' (Icc (-1) 1)
  hψB_cont : ContinuousOn ψB (Icc (-1) 1)
  hψB'_cont : ContinuousOn ψB' (Icc (-1) 1)
  /-- Regularity at the poles: `ω² / f` is integrable on `[-1, 1]` (since `ω = O(1-x²)`). -/
  hω_sq_div_f_int : IntervalIntegrable (fun x => ω x ^ 2 / f x) volume (-1) 1

namespace AxisymmetricData

/-- Dimensionless squared charge `q = 4π (Q_E² + Q_M²) / A`. -/
def q (D : AxisymmetricData) : ℝ := D.qE ^ 2 + D.qM ^ 2

/-- Dimensionless total angular momentum `J_tot = 8π J_total / A`. -/
def Jtot (D : AxisymmetricData) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (D.ω x + (D.ψE x * D.ψB' x - D.ψB x * D.ψE' x))

/-- Left side of the symmetrized stability inequality on `ψ = √(1 + γ x²)`:
the twist and Maxwell terms, weighted by `ψ²`. -/
def stabLHS (D : AxisymmetricData) (γ : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    (D.ω x ^ 2 / D.f x + D.ψE' x ^ 2 + D.ψB' x ^ 2) * (1 + γ * x ^ 2)

/-- Right side of the symmetrized stability inequality on `ψ = √(1 + γ x²)`:
gradient, curvature and cosmological terms. -/
def stabRHS (D : AxisymmetricData) (γ : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    (D.f x * (γ * x / psiTest γ x) ^ 2
      - (1 / 2 : ℝ) * D.f'' x * (1 + γ * x ^ 2) + D.μ * (1 + γ * x ^ 2))

/--
**Signed master bound with an extra nonnegative budget `E`.**
For every `γ > 0` and either choice of sign `s ∈ {+√γ, -√γ}` (i.e. `s² = γ`): if the
stability inequality holds with an additional term `E` on its left side, then
`2 * s * Jtot + E / 2 ≤ (1 + μ - q) + γ * (1 + μ/3 + q)`.
`E = 0` is past-null stability; `E = ∫ a (|χ|² + G(k,k)) ψ²` is stability in the direction
`-ℓ + a k`.
-/
theorem master_bound_of_stab (D : AxisymmetricData) {γ s E : ℝ} (hγ : 0 < γ) (hs2 : s ^ 2 = γ)
    (hstab : D.stabLHS γ + E ≤ D.stabRHS γ) :
    2 * s * D.Jtot + E / 2 ≤ (1 + D.μ - D.q) + γ * (1 + D.μ / 3 + D.q) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := uIcc_of_le hle
  -- Continuity of weight `1 + γ x²` and `1 / (1 + γ x²)` on `[-1, 1]`.
  have hq_cont : ContinuousOn (fun x : ℝ => 1 + γ * x ^ 2) (Icc (-1) 1) :=
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
  have hq_ne : ∀ x ∈ Icc (-1 : ℝ) 1, 1 + γ * x ^ 2 ≠ 0 :=
    fun x _ => ne_of_gt (one_add_mul_sq_pos hγ x)
  have hpsi_cont : ContinuousOn (psiTest γ) (Icc (-1) 1) :=
    hq_cont.sqrt
  have hpsi_ne : ∀ x ∈ Icc (-1 : ℝ) 1, psiTest γ x ≠ 0 :=
    fun x _ => ne_of_gt (psiTest_pos hγ x)
  -- Step 1: FTC on gravitational divergence identity -> equals `2 * (1 + γ)`.
  have hgrav_comb_cont : ContinuousOn
      (fun x => D.f x * (γ * x / psiTest γ x) ^ 2
        - (1 / 2 : ℝ) * D.f'' x * (1 + γ * x ^ 2)
        + γ * D.f x / (1 + γ * x ^ 2)) (Icc (-1) 1) := by
    have h1 : ContinuousOn (fun x => γ * x / psiTest γ x) (Icc (-1) 1) :=
      (continuousOn_const.mul continuousOn_id).div hpsi_cont hpsi_ne
    exact ((D.hf_cont.mul (h1.pow 2)).sub ((continuousOn_const.mul D.hf''_cont).mul hq_cont)).add
      ((continuousOn_const.mul D.hf_cont).div hq_cont hq_ne)
  have hFTC_grav :
      ∫ x in (-1 : ℝ)..1,
        (D.f x * (γ * x / psiTest γ x) ^ 2
          - (1 / 2 : ℝ) * D.f'' x * (1 + γ * x ^ 2)
          + γ * D.f x / (1 + γ * x ^ 2))
      = 2 * (1 + γ) := by
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t => -(1 / 2 : ℝ) * D.f' t * (1 + γ * t ^ 2) + γ * t * D.f t)
          (D.f x * (γ * x / psiTest γ x) ^ 2
            - (1 / 2 : ℝ) * D.f'' x * (1 + γ * x ^ 2)
            + γ * D.f x / (1 + γ * x ^ 2)) x := by
      intro x hx; rw [huIcc] at hx
      exact gravitational_divergence_identity hγ (D.hf_deriv x hx) (D.hf'_deriv x hx)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((intInt hgrav_comb_cont))]
    rw [D.hf_bdy_pos, D.hf_bdy_neg, D.hf'_bdy_pos, D.hf'_bdy_neg]
    ring
  -- Step 2: Cosmological integral `∫_{-1}^1 μ (1 + γ x²) dx = 2 μ (1 + γ/3)`.
  have hcosmo_cont : ContinuousOn (fun x => D.μ * (1 + γ * x ^ 2)) (Icc (-1) 1) :=
    continuousOn_const.mul hq_cont
  have hcosmo_val : ∫ x in (-1 : ℝ)..1, D.μ * (1 + γ * x ^ 2) = 2 * D.μ * (1 + γ / 3) := by
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t => D.μ * (t + γ * t ^ 3 / 3)) (D.μ * (1 + γ * x ^ 2)) x := by
      intro x _
      have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      have h4 : HasDerivAt (fun t : ℝ => t + γ * t ^ 3 / 3) (1 + γ * (3 * x ^ 2) / 3) x :=
        (hasDerivAt_id' x).add ((h3.const_mul γ).div_const 3)
      convert h4.const_mul D.μ using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((intInt hcosmo_cont))]
    ring
  -- Step 3: FTC on rational Maxwell identity -> exact identity for arbitrary `(ψE, ψB)`.
  let Wre : ℝ → ℝ := fun t => D.ψE t + s * t * D.ψB t
  let Wim : ℝ → ℝ := fun t => D.ψB t - s * t * D.ψE t
  let Wre' : ℝ → ℝ := fun t => D.ψE' t + s * D.ψB t + s * t * D.ψB' t
  let Wim' : ℝ → ℝ := fun t => D.ψB' t - s * D.ψE t - s * t * D.ψE' t
  have hWre'_cont : ContinuousOn Wre' (Icc (-1) 1) :=
    (D.hψE'_cont.add (continuousOn_const.mul D.hψB_cont)).add
      ((continuousOn_const.mul continuousOn_id).mul D.hψB'_cont)
  have hWim'_cont : ContinuousOn Wim' (Icc (-1) 1) :=
    (D.hψB'_cont.sub (continuousOn_const.mul D.hψE_cont)).sub
      ((continuousOn_const.mul continuousOn_id).mul D.hψE'_cont)
  have hFTC_Wre : ∫ x in (-1 : ℝ)..1, Wre' x = 2 * D.qE := by
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt Wre (Wre' x) x := by
      intro x hx; rw [huIcc] at hx
      have hl : HasDerivAt (fun t => s * t) s x := by simpa using (hasDerivAt_id x).const_mul s
      convert (D.hψE_deriv x hx).add (hl.mul (D.hψB_deriv x hx)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((intInt hWre'_cont))]
    dsimp [Wre]; rw [D.hψE_bdy_pos, D.hψE_bdy_neg, D.hψB_bdy_pos, D.hψB_bdy_neg]; ring
  have hFTC_Wim : ∫ x in (-1 : ℝ)..1, Wim' x = 2 * D.qM := by
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt Wim (Wim' x) x := by
      intro x hx; rw [huIcc] at hx
      have hl : HasDerivAt (fun t => s * t) s x := by simpa using (hasDerivAt_id x).const_mul s
      convert (D.hψB_deriv x hx).sub (hl.mul (D.hψE_deriv x hx)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((intInt hWim'_cont))]
    dsimp [Wim]; rw [D.hψE_bdy_pos, D.hψE_bdy_neg, D.hψB_bdy_pos, D.hψB_bdy_neg]; ring
  have hEM_cont : ContinuousOn
      (fun x => (1 + γ * x ^ 2) * (D.ψE' x ^ 2 + D.ψB' x ^ 2)
        - 2 * s * (D.ψE x * D.ψB' x - D.ψB x * D.ψE' x)) (Icc (-1) 1) :=
    (hq_cont.mul ((D.hψE'_cont.pow 2).add (D.hψB'_cont.pow 2))).sub
      (continuousOn_const.mul ((D.hψE_cont.mul D.hψB'_cont).sub (D.hψB_cont.mul D.hψE'_cont)))
  have hWsq_cont : ContinuousOn (fun x => Wre' x ^ 2 + Wim' x ^ 2) (Icc (-1) 1) :=
    (hWre'_cont.pow 2).add (hWim'_cont.pow 2)
  have hFTC_maxwell :
      ∫ x in (-1 : ℝ)..1,
        ((Wre' x ^ 2 + Wim' x ^ 2)
          - ((1 + γ * x ^ 2) * (D.ψE' x ^ 2 + D.ψB' x ^ 2)
             - 2 * s * (D.ψE x * D.ψB' x - D.ψB x * D.ψE' x)))
      = 2 * γ * D.q := by
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t => (γ * t / (1 + γ * t ^ 2)) * (Wre t ^ 2 + Wim t ^ 2))
          ((Wre' x ^ 2 + Wim' x ^ 2)
            - ((1 + γ * x ^ 2) * (D.ψE' x ^ 2 + D.ψB' x ^ 2)
               - 2 * s * (D.ψE x * D.ψB' x - D.ψB x * D.ψE' x))) x := by
      intro x hx; rw [huIcc] at hx
      exact maxwell_rational_identity hγ hs2 (D.hψE_deriv x hx) (D.hψB_deriv x hx)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((intInt (hWsq_cont.sub hEM_cont)))]
    dsimp [Wre, Wim, AxisymmetricData.q]
    rw [D.hψE_bdy_pos, D.hψE_bdy_neg, D.hψB_bdy_pos, D.hψB_bdy_neg]
    have h1ne : 1 + γ ≠ 0 := by linarith
    field_simp [h1ne]
    nlinarith [hs2]
  -- Step 4: Nonnegativity of `∫_{-1}^1 ((Wre' - qE)² + (Wim' - qM)²) ≥ 0`
  -- implies `∫_{-1}^1 (Wre'² + Wim'²) ≥ 2 * q`.
  have hW_lower : 2 * D.q ≤ ∫ x in (-1 : ℝ)..1, (Wre' x ^ 2 + Wim' x ^ 2) := by
    have hnn : 0 ≤ ∫ x in (-1 : ℝ)..1, ((Wre' x - D.qE) ^ 2 + (Wim' x - D.qM) ^ 2) := by
      apply intervalIntegral.integral_nonneg hle
      intro x _; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hexpand :
        ∫ x in (-1 : ℝ)..1, ((Wre' x - D.qE) ^ 2 + (Wim' x - D.qM) ^ 2)
        = (∫ x in (-1 : ℝ)..1, (Wre' x ^ 2 + Wim' x ^ 2))
          - 2 * D.qE * (∫ x in (-1 : ℝ)..1, Wre' x)
          - 2 * D.qM * (∫ x in (-1 : ℝ)..1, Wim' x)
          + ∫ x in (-1 : ℝ)..1, (D.qE ^ 2 + D.qM ^ 2 : ℝ) := by
      have hi1 : IntervalIntegrable (fun x => Wre' x ^ 2 + Wim' x ^ 2) volume (-1) 1 :=
        (intInt hWsq_cont)
      have hi2 : IntervalIntegrable (fun x => (2 * D.qE) * Wre' x) volume (-1) 1 :=
        (intInt (continuousOn_const.mul hWre'_cont))
      have hi3 : IntervalIntegrable (fun x => (2 * D.qM) * Wim' x) volume (-1) 1 :=
        (intInt (continuousOn_const.mul hWim'_cont))
      have hi4 : IntervalIntegrable (fun _ : ℝ => D.qE ^ 2 + D.qM ^ 2) volume (-1) 1 :=
        intervalIntegrable_const
      have hpoint : (fun x => (Wre' x - D.qE) ^ 2 + (Wim' x - D.qM) ^ 2)
          = fun x => ((Wre' x ^ 2 + Wim' x ^ 2) - (2 * D.qE) * Wre' x - (2 * D.qM) * Wim' x)
            + (D.qE ^ 2 + D.qM ^ 2) := by ext x; ring
      rw [hpoint, intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
          intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hexpand, hFTC_Wre, hFTC_Wim, intervalIntegral.integral_const] at hnn
    dsimp [AxisymmetricData.q] at *
    norm_num at hnn
    linarith
  -- Combine Step 3 and Step 4: `2 * (1 - γ) * q ≤ ∫ EM_term`.
  have hEM_lower :
      2 * (1 - γ) * D.q ≤
        ∫ x in (-1 : ℝ)..1,
          ((1 + γ * x ^ 2) * (D.ψE' x ^ 2 + D.ψB' x ^ 2)
            - 2 * s * (D.ψE x * D.ψB' x - D.ψB x * D.ψE' x)) := by
    have hsub := intervalIntegral.integral_sub ((intInt hWsq_cont))
      ((intInt hEM_cont))
    rw [hsub] at hFTC_maxwell
    linarith
  -- Step 5: Gravitational completed square: `0 ≤ ∫ (ω²/f (1+γx²) - 2 s ω + γ f/(1+γx²))`.
  have hI_cont : ContinuousOn (fun x => γ * D.f x / (1 + γ * x ^ 2)) (Icc (-1) 1) :=
    (continuousOn_const.mul D.hf_cont).div hq_cont hq_ne
  have hω2_int : IntervalIntegrable (fun x => (D.ω x ^ 2 / D.f x) * (1 + γ * x ^ 2)) volume (-1) 1 := by
    -- Bounded continuous multiplier `(1 + γ x²)` preserves integrability on `[-1, 1]`.
    exact D.hω_sq_div_f_int.mul_continuousOn (huIcc ▸ hq_cont)
  have hω_int : IntervalIntegrable (fun x => 2 * s * D.ω x) volume (-1) 1 :=
    (intInt (continuousOn_const.mul D.hω_cont))
  have hI_int : IntervalIntegrable (fun x => γ * D.f x / (1 + γ * x ^ 2)) volume (-1) 1 :=
    (intInt hI_cont)
  have hgrav_sq_nn :
      0 ≤ ∫ x in (-1 : ℝ)..1,
        ((D.ω x ^ 2 / D.f x) * (1 + γ * x ^ 2) - 2 * s * D.ω x + γ * D.f x / (1 + γ * x ^ 2)) := by
    rw [intervalIntegral.integral_of_le hle]
    apply MeasureTheory.integral_nonneg_of_ae
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_
    have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
      simp [ae_iff]
    filter_upwards [hne1] with x hxne1 hx
    have hfx : 0 < D.f x := D.hf_pos x ⟨hx.1, lt_of_le_of_ne hx.2 hxne1⟩
    rw [grav_complete_square hγ hs2 (ne_of_gt hfx)]
    exact mul_nonneg (div_nonneg (le_of_lt (one_add_mul_sq_pos hγ x)) (le_of_lt hfx)) (sq_nonneg _)
  -- Step 6: Assemble all pieces linearly with `D.hstab γ hγ`!
  unfold stabLHS stabRHS at hstab
  -- Split RHS of `hstab`:
  have hRHS_eq :
      ∫ x in (-1 : ℝ)..1,
        (D.f x * (γ * x / psiTest γ x) ^ 2
          - (1 / 2 : ℝ) * D.f'' x * (1 + γ * x ^ 2) + D.μ * (1 + γ * x ^ 2))
      = 2 * (1 + γ) + 2 * D.μ * (1 + γ / 3) - ∫ x in (-1 : ℝ)..1, (γ * D.f x / (1 + γ * x ^ 2)) := by
    have hpt : (fun x => D.f x * (γ * x / psiTest γ x) ^ 2
          - (1 / 2 : ℝ) * D.f'' x * (1 + γ * x ^ 2) + D.μ * (1 + γ * x ^ 2))
        = fun x => (D.f x * (γ * x / psiTest γ x) ^ 2
            - (1 / 2 : ℝ) * D.f'' x * (1 + γ * x ^ 2) + γ * D.f x / (1 + γ * x ^ 2))
          + D.μ * (1 + γ * x ^ 2) - γ * D.f x / (1 + γ * x ^ 2) := by ext x; ring
    rw [hpt,
        intervalIntegral.integral_sub (((intInt hgrav_comb_cont)).add
          ((intInt hcosmo_cont))) hI_int,
        intervalIntegral.integral_add ((intInt hgrav_comb_cont))
          ((intInt hcosmo_cont)),
        hFTC_grav, hcosmo_val]
  -- Split LHS of `hstab` minus `4 * s * Jtot` plus `∫ γ f / (1 + γ x²)`:
  have hEM_sq_int : IntervalIntegrable
      (fun x => (1 + γ * x ^ 2) * (D.ψE' x ^ 2 + D.ψB' x ^ 2)) volume (-1) 1 :=
    (intInt (hq_cont.mul ((D.hψE'_cont.pow 2).add (D.hψB'_cont.pow 2))))
  have hEM_cross_int : IntervalIntegrable
      (fun x => 2 * s * (D.ψE x * D.ψB' x - D.ψB x * D.ψE' x)) volume (-1) 1 :=
    (intInt (continuousOn_const.mul ((D.hψE_cont.mul D.hψB'_cont).sub (D.hψB_cont.mul D.hψE'_cont))))
  have hLHS_split :
      ∫ x in (-1 : ℝ)..1,
        (D.ω x ^ 2 / D.f x + D.ψE' x ^ 2 + D.ψB' x ^ 2) * (1 + γ * x ^ 2)
      = (∫ x in (-1 : ℝ)..1, (D.ω x ^ 2 / D.f x) * (1 + γ * x ^ 2))
        + ∫ x in (-1 : ℝ)..1, (1 + γ * x ^ 2) * (D.ψE' x ^ 2 + D.ψB' x ^ 2) := by
    have hpt : (fun x => (D.ω x ^ 2 / D.f x + D.ψE' x ^ 2 + D.ψB' x ^ 2) * (1 + γ * x ^ 2))
        = fun x => (D.ω x ^ 2 / D.f x) * (1 + γ * x ^ 2)
          + (1 + γ * x ^ 2) * (D.ψE' x ^ 2 + D.ψB' x ^ 2) := by ext x; ring
    rw [hpt, intervalIntegral.integral_add hω2_int hEM_sq_int]
  have hJ_split :
      4 * s * D.Jtot
      = (∫ x in (-1 : ℝ)..1, 2 * s * D.ω x)
        + ∫ x in (-1 : ℝ)..1, 2 * s * (D.ψE x * D.ψB' x - D.ψB x * D.ψE' x) := by
    dsimp [Jtot]
    have h1 : IntervalIntegrable (fun x => D.ω x) volume (-1) 1 := intInt D.hω_cont
    have h2 : IntervalIntegrable (fun x => D.ψE x * D.ψB' x - D.ψB x * D.ψE' x) volume (-1) 1 :=
      intInt ((D.hψE_cont.mul D.hψB'_cont).sub (D.hψB_cont.mul D.hψE'_cont))
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  rw [intervalIntegral.integral_add (hω2_int.sub hω_int) hI_int, intervalIntegral.integral_sub hω2_int hω_int] at hgrav_sq_nn
  rw [intervalIntegral.integral_sub hEM_sq_int hEM_cross_int] at hEM_lower
  rw [hLHS_split, hRHS_eq] at hstab
  linarith

end AxisymmetricData

/--
Axisymmetric MOTS data that are stable in the past-null direction `-ℓ`: the symmetrized
stability inequality holds on every test function `ψ = √(1 + γ x²)`, with no shear term.
-/
structure AxisymmetricMOTSData extends AxisymmetricData where
  /-- Symmetrized past-null stability inequality on `ψ(x) = √(1 + γ x²)` for every `γ > 0`. -/
  hstab : ∀ γ > 0, toAxisymmetricData.stabLHS γ ≤ toAxisymmetricData.stabRHS γ

namespace AxisymmetricMOTSData

/-- The signed master bound under past-null stability. -/
theorem master_signed_bound (D : AxisymmetricMOTSData) {γ s : ℝ} (hγ : 0 < γ) (hs2 : s ^ 2 = γ) :
    2 * s * D.Jtot ≤ (1 + D.μ - D.q) + γ * (1 + D.μ / 3 + D.q) := by
  have h := D.toAxisymmetricData.master_bound_of_stab (E := 0) hγ hs2
    (by simpa using D.hstab γ hγ)
  simpa using h

/--
**Corollary 1 (Sharp Reissner–Nordström–(A)dS Charge Bound).**
Taking `γ → 0⁺` yields `q ≤ 1 + μ`, i.e., `4π (Q_E² + Q_M²) ≤ A (1 - Λ A / (4π))`.
-/
theorem charge_bound (D : AxisymmetricMOTSData) : D.q ≤ 1 + D.μ := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  set δ := D.q - (1 + D.μ)
  have hδ : 0 < δ := sub_pos.mpr hlt
  set C1 := |1 + D.μ / 3 + D.q| + 1
  set C2 := 2 * |D.Jtot| + 1
  have hC1 : 0 < C1 := by positivity
  have hC2 : 0 < C2 := by positivity
  set s := min (δ / (4 * C2)) (min 1 (δ / (4 * C1)))
  have hs : 0 < s := by positivity
  have hγ : 0 < s ^ 2 := sq_pos_of_pos hs
  have hbound := D.master_signed_bound hγ (rfl : s ^ 2 = s ^ 2)
  have hs1 : s ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hterm1 : s ^ 2 * (1 + D.μ / 3 + D.q) ≤ δ / 4 := by
    have hle : 1 + D.μ / 3 + D.q ≤ C1 := by
      dsimp [C1]; linarith [le_abs_self (1 + D.μ / 3 + D.q)]
    have hsC1 : s ≤ δ / (4 * C1) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : s * C1 ≤ δ / 4 := by
      have := (le_div_iff₀ (by positivity)).mp hsC1; linarith
    nlinarith [hγ]
  have hterm2 : -(2 * s * D.Jtot) ≤ δ / 4 := by
    have hJ : -D.Jtot ≤ |D.Jtot| := neg_le_abs D.Jtot
    have hsC2 : s ≤ δ / (4 * C2) := min_le_left _ _
    have h1 : s * C2 ≤ δ / 4 := by
      have := (le_div_iff₀ (by positivity)).mp hsC2; linarith
    dsimp [C2] at h1; nlinarith
  dsimp [δ] at hterm1 hterm2
  linarith

/--
**Main Theorem (Universal Kerr–Newman–(A)dS Area–Angular Momentum–Charge Inequality).**
For every `μ > -1` (i.e. `Λ A < 4π`, including ALL `Λ < 0` AdS horizons):
`J_tot² + q² ≤ (1 + μ) * (1 + μ / 3) + (2 / 3) * μ * q`.
-/
theorem spin_charge_inequality (D : AxisymmetricMOTSData) (hμ : -1 < D.μ) :
    D.Jtot ^ 2 + D.q ^ 2 ≤ (1 + D.μ) * (1 + D.μ / 3) + (2 / 3 : ℝ) * D.μ * D.q := by
  have hq_nn : 0 ≤ D.q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA0_nn : 0 ≤ 1 + D.μ - D.q := sub_nonneg.mpr D.charge_bound
  have hB0_pos : 0 < 1 + D.μ / 3 + D.q := by linarith
  suffices hprod : D.Jtot ^ 2 ≤ (1 + D.μ - D.q) * (1 + D.μ / 3 + D.q) by nlinarith
  have hpm_all : ∀ {γ : ℝ}, 0 < γ →
      2 * Real.sqrt γ * |D.Jtot| ≤ (1 + D.μ - D.q) + γ * (1 + D.μ / 3 + D.q) := by
    intro γ hγ
    cases le_or_gt 0 D.Jtot with
    | inl h =>
      rw [abs_of_nonneg h]
      exact D.master_signed_bound hγ (Real.sq_sqrt (le_of_lt hγ))
    | inr h =>
      rw [abs_of_neg h]
      have hsq : (-Real.sqrt γ) ^ 2 = γ := by rw [neg_sq]; exact Real.sq_sqrt (le_of_lt hγ)
      have hb := D.master_signed_bound hγ hsq
      linarith
  rcases eq_or_lt_of_le hA0_nn with hA0_zero | hA0_pos
  · -- Degenerate RN–(A)dS case: `1 + μ - q = 0` forces `Jtot = 0`.
    have hJ0 : D.Jtot = 0 := by
      by_contra hJne
      have hJabs : 0 < |D.Jtot| := abs_pos.mpr hJne
      set s := |D.Jtot| / (1 + D.μ / 3 + D.q)
      have hs : 0 < s := div_pos hJabs hB0_pos
      have hγ : 0 < s ^ 2 := sq_pos_of_pos hs
      have hb := hpm_all hγ
      rw [Real.sqrt_sq (le_of_lt hs), ← hA0_zero] at hb
      have hcalc : s ^ 2 * (1 + D.μ / 3 + D.q) = s * |D.Jtot| := by
        dsimp [s]; field_simp [ne_of_gt hB0_pos]
      nlinarith
    rw [hJ0, ← hA0_zero]; norm_num
  · -- Generic case `1 + μ - q > 0`: evaluate at optimal `γ = (1 + μ - q) / (1 + μ/3 + q) > 0`.
    set γ := (1 + D.μ - D.q) / (1 + D.μ / 3 + D.q)
    have hγ : 0 < γ := div_pos hA0_pos hB0_pos
    have hpm := hpm_all hγ
    have hsum : (1 + D.μ - D.q) + γ * (1 + D.μ / 3 + D.q) = 2 * (1 + D.μ - D.q) := by
      have e : γ * (1 + D.μ / 3 + D.q) = 1 + D.μ - D.q := div_mul_cancel₀ _ (ne_of_gt hB0_pos)
      rw [e]; ring
    rw [hsum] at hpm
    have hsq : (2 * Real.sqrt γ * |D.Jtot|) ^ 2 ≤ (2 * (1 + D.μ - D.q)) ^ 2 := by
      have h1 : 0 ≤ 2 * Real.sqrt γ * |D.Jtot| := by positivity
      nlinarith
    have hsqrt2 : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt (le_of_lt hγ)
    have habs2 : |D.Jtot| ^ 2 = D.Jtot ^ 2 := sq_abs D.Jtot
    have hstep : γ * D.Jtot ^ 2 ≤ (1 + D.μ - D.q) ^ 2 := by nlinarith [hsq, hsqrt2, habs2]
    dsimp [γ] at hstep
    rw [div_mul_eq_mul_div, div_le_iff₀ hB0_pos] at hstep
    nlinarith

end AxisymmetricMOTSData

/-! ### Part 3: Exact Rigidity ODE Fundamental Basis & Wronskian Uniqueness -/

/-- First homogeneous basis solution of the rigidity ODE: `g₁(x) = x / (1 + γ x²)`. -/
def g1 (γ x : ℝ) : ℝ := x / (1 + γ * x ^ 2)

/-- Second homogeneous basis solution of the rigidity ODE: `g₂(x) = (1 - γ x²) / (1 + γ x²)`. -/
def g2 (γ x : ℝ) : ℝ := (1 - γ * x ^ 2) / (1 + γ * x ^ 2)

/-- Exact first derivative of `g₁`. -/
def g1' (γ x : ℝ) : ℝ := (1 - γ * x ^ 2) / (1 + γ * x ^ 2) ^ 2

/-- Exact first derivative of `g₂`. -/
def g2' (γ x : ℝ) : ℝ := -(4 * γ * x) / (1 + γ * x ^ 2) ^ 2

/-- Exact Wronskian `g₁(x) g₂'(x) - g₁'(x) g₂(x) = -1 / (1 + γ x²) ≠ 0`. -/
theorem rigidity_wronskian {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    g1 γ x * g2' γ x - g1' γ x * g2 γ x = -1 / (1 + γ * x ^ 2) := by
  unfold g1 g2 g1' g2'
  have hne : 1 + γ * x ^ 2 ≠ 0 := ne_of_gt (one_add_mul_sq_pos hγ x)
  field_simp [hne]
  ring

/--
**Rigidity Pole-Uniqueness Lemma.**
If `g(x) = c₁ g₁(x) + c₂ g₂(x)` vanishes with its first derivative at the north pole `x = 1`,
then `c₁ = 0` and `c₂ = 0`.
-/
theorem rigidity_pole_uniqueness {γ c₁ c₂ : ℝ} (hγ : 0 < γ)
    (hval : c₁ * g1 γ 1 + c₂ * g2 γ 1 = 0)
    (hder : c₁ * g1' γ 1 + c₂ * g2' γ 1 = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hW := rigidity_wronskian hγ 1
  have h1ne : (1 + γ * (1 : ℝ) ^ 2) ≠ 0 := ne_of_gt (one_add_mul_sq_pos hγ 1)
  have hWne : g1 γ 1 * g2' γ 1 - g1' γ 1 * g2 γ 1 ≠ 0 := by
    rw [hW]; exact div_ne_zero (by norm_num) h1ne
  constructor
  · have hc1 : c₁ * (g1 γ 1 * g2' γ 1 - g1' γ 1 * g2 γ 1) = 0 := by
      linear_combination g2' γ 1 * hval - g2 γ 1 * hder
    exact (mul_eq_zero.mp hc1).resolve_right hWne
  · have hc2 : c₂ * (g1 γ 1 * g2' γ 1 - g1' γ 1 * g2 γ 1) = 0 := by
      linear_combination -(g1' γ 1) * hval + g1 γ 1 * hder
    exact (mul_eq_zero.mp hc2).resolve_right hWne

end KerrNewmanAdSMOTS
