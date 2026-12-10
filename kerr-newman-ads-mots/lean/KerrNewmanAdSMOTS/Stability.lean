module
public import KerrNewmanAdSMOTS.Core

/-!
# The stability-operator split: past-null versus spacelike stability

Let `k` (outgoing, `θ_k = 0`) and `ℓ` be null normals of a MOTS with `g(k, ℓ) = -1`, and let
`v_a = -ℓ + a k` with `a ≥ 0` (`g(v_a, v_a) = 2a`; past-null iff `a = 0`, spacelike iff `a > 0`).
The first variation of `θ_k` along `ψ v_a` is

`L_a ψ = -Δψ + 2 ω·Dψ + (½R - |ω|² + div ω - G(k,ℓ)) ψ - a (|χ|² + G(k,k)) ψ`.

* Part A records the zeroth-order (potential) part of this split pointwise: the shear enters
  only through `a (|χ|² + G(k,k))`, which is absent for `a = 0` and invariant under boosts.
* Part B carries the term through the reduced axisymmetric inequality: stability in the
  direction `v_a` gives a quantitative bound on `∫ a (|χ|² + G(k,k)) ψ²`, and equality in the
  area–angular momentum–charge inequality forces `a (|χ|² + G(k,k)) ≡ 0`.
* Part C shows that the past-null hypotheses (`a = 0`) admit equality data and place no
  condition on the shear.

Scope: Part A is algebra on the pointwise coefficients. Parts B and C concern the reduced
one-dimensional hypotheses of `Core.lean`; the derivation of those hypotheses from the geometry
of a MOTS is not formalized here.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set intervalIntegral

namespace KerrNewmanAdSMOTS

/-! ### Part A: pointwise split of the stability potential -/

/-- Pointwise coefficients entering the zeroth-order part of the MOTS stability operator. -/
structure StabilityJet where
  /-- `½ R_Σ`. -/
  halfR : ℝ
  /-- `|ω|²`. -/
  omegaSq : ℝ
  /-- `div ω`. -/
  divOmega : ℝ
  /-- `G(k, ℓ)`. -/
  Gkl : ℝ
  /-- `|χ^{(k)}|²`, the squared norm of the outgoing shear. -/
  shearSq : ℝ
  /-- `G(k, k)`. -/
  Gkk : ℝ

namespace StabilityJet

/-- Potential of the past-null operator `L_{-ℓ}`. -/
def nullPotential (P : StabilityJet) : ℝ := P.halfR - P.omegaSq + P.divOmega - P.Gkl

/-- Potential of the operator `L_a` in the direction `-ℓ + a k`. -/
def dirPotential (P : StabilityJet) (a : ℝ) : ℝ := P.nullPotential - a * (P.shearSq + P.Gkk)

/-- `g(α k + β ℓ, α k + β ℓ)` for `g(k, ℓ) = -1`. -/
def normSq (α β : ℝ) : ℝ := -2 * α * β

/-- The direction `-ℓ + a k` has squared norm `2a`: null for `a = 0`, spacelike for `a > 0`. -/
theorem normSq_direction (a : ℝ) : normSq a (-1) = 2 * a := by
  unfold normSq; ring

/-- The unit spacelike normal `ν = (k - ℓ)/√2` is `(1/√2)(-ℓ + a k)` with `a = 1`. -/
theorem normSq_unit : normSq (1 / √2) (-(1 / √2)) = 1 := by
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  unfold normSq
  field_simp
  linarith

/-- The past-null operator is the `a = 0` member of the family. -/
theorem dirPotential_zero (P : StabilityJet) : P.dirPotential 0 = P.nullPotential := by
  simp [dirPotential]

/-- **The past-null potential does not contain the shear.** -/
theorem nullPotential_shear_free (P : StabilityJet) (c : ℝ) :
    ({ P with shearSq := c } : StabilityJet).nullPotential = P.nullPotential := rfl

/-- The directional potential depends on the shear exactly through `-a |χ|²`. -/
theorem dirPotential_shear (P : StabilityJet) (a c : ℝ) :
    ({ P with shearSq := c } : StabilityJet).dirPotential a
      = P.dirPotential a - a * (c - P.shearSq) := by
  simp only [dirPotential, nullPotential]; ring

/-- Constant boost `k ↦ e^φ k`, `ℓ ↦ e^{-φ} ℓ`: `|χ^{(k)}|²` and `G(k,k)` scale by `e^{2φ}`;
`ω`, `R`, `G(k,ℓ)` are unchanged. -/
def boost (P : StabilityJet) (φ : ℝ) : StabilityJet :=
  { P with shearSq := exp (2 * φ) * P.shearSq, Gkk := exp (2 * φ) * P.Gkk }

theorem boost_nullPotential (P : StabilityJet) (φ : ℝ) :
    (P.boost φ).nullPotential = P.nullPotential := rfl

/-- **Boost-gauge normalization.** `-ℓ + a k = e^φ (-ℓ' + a e^{-2φ} k')`, and the weighted
term `a (|χ|² + G(k,k))` is boost invariant: only the product is geometric. -/
theorem boost_dirPotential (P : StabilityJet) (a φ : ℝ) :
    (P.boost φ).dirPotential (exp (-(2 * φ)) * a) = P.dirPotential a := by
  have h : exp (-(2 * φ)) * exp (2 * φ) = 1 := by rw [← exp_add]; simp
  simp only [dirPotential, boost, nullPotential]
  linear_combination (-(a * (P.shearSq + P.Gkk))) * h

/-- Under the null energy condition the potential decreases as the direction tilts
outward. -/
theorem dirPotential_antitone (P : StabilityJet) {a a' : ℝ} (h : a ≤ a')
    (hn : 0 ≤ P.shearSq + P.Gkk) : P.dirPotential a' ≤ P.dirPotential a := by
  have := mul_le_mul_of_nonneg_right h hn
  simp only [dirPotential]; linarith

/-- **Spacelike stability implies past-null stability, pointwise.** If `ψ ≥ 0` is a
supersolution for the direction `a'` (`D` is the derivative part `-Δψ + 2 ω·Dψ` at the
point), then it is a supersolution for every `a ≤ a'`, in particular for `a = 0`. -/
theorem supersolution_transfer (P : StabilityJet) {a a' ψ D : ℝ} (hψ : 0 ≤ ψ) (h : a ≤ a')
    (hn : 0 ≤ P.shearSq + P.Gkk) (hs : 0 ≤ D + P.dirPotential a' * ψ) :
    0 ≤ D + P.dirPotential a * ψ := by
  have := mul_le_mul_of_nonneg_right (P.dirPotential_antitone h hn) hψ
  linarith

end StabilityJet

/-! ### Part B: stability in the direction `-ℓ + a k` in the reduced inequality -/

/--
Axisymmetric data that are stable in the direction `-ℓ + a k`. The function
`S = R₀² [a (|χ^{(k)}|² + G(k,k)) + 8π T^mat(ℓ,k)] ≥ 0` collects the nonnegative zeroth-order
terms beyond the past-null operator; it enters the symmetrized stability inequality with
weight `ψ² = 1 + γ x²`.
-/
structure DirectedMOTSData extends AxisymmetricData where
  /-- `S = R₀² · (a · (|χ^{(k)}|² + G(k,k)) + 8π T^mat(ℓ,k))`. -/
  S : ℝ → ℝ
  hS_cont : ContinuousOn S (Icc (-1) 1)
  hS_nonneg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ S x
  /-- Symmetrized stability inequality in the direction `-ℓ + a k`. -/
  hstab_dir : ∀ γ > 0,
    toAxisymmetricData.stabLHS γ + (∫ x in (-1 : ℝ)..1, S x * (1 + γ * x ^ 2))
      ≤ toAxisymmetricData.stabRHS γ

namespace DirectedMOTSData

/-- The weighted shear budget `∫ a (|χ|² + G(k,k)) ψ²`. -/
def shearBudget (D : DirectedMOTSData) (γ : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, D.S x * (1 + γ * x ^ 2)

lemma weight_cont (γ : ℝ) : ContinuousOn (fun x : ℝ => 1 + γ * x ^ 2) (Icc (-1) 1) := by
  fun_prop

lemma integral_S_le_budget (D : DirectedMOTSData) {γ : ℝ} (hγ : 0 < γ) :
    (∫ x in (-1 : ℝ)..1, D.S x) ≤ D.shearBudget γ := by
  have hc : ContinuousOn (fun x => D.S x * (1 + γ * x ^ 2)) (Icc (-1) 1) :=
    D.hS_cont.mul (weight_cont γ)
  apply intervalIntegral.integral_mono_on (by norm_num) (intInt D.hS_cont) (intInt hc)
  intro x hx
  have h1 : 0 ≤ γ * x ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + γ * x ^ 2 by linarith) (D.hS_nonneg x hx)
  show D.S x ≤ D.S x * (1 + γ * x ^ 2)
  linarith

lemma integral_S_nonneg (D : DirectedMOTSData) : 0 ≤ ∫ x in (-1 : ℝ)..1, D.S x :=
  intervalIntegral.integral_nonneg (by norm_num) D.hS_nonneg

theorem shearBudget_nonneg (D : DirectedMOTSData) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ D.shearBudget γ :=
  D.integral_S_nonneg.trans (D.integral_S_le_budget hγ)

/-- **Spacelike stability implies past-null stability** in the reduced inequality. -/
def toNull (D : DirectedMOTSData) : AxisymmetricMOTSData :=
  { D.toAxisymmetricData with
    hstab := fun γ hγ => by
      have h := D.hstab_dir γ hγ
      have h0 := D.shearBudget_nonneg hγ
      unfold shearBudget at h0
      linarith }

/-- **Master bound with the shear budget.** -/
theorem directed_master_bound (D : DirectedMOTSData) {γ s : ℝ} (hγ : 0 < γ) (hs2 : s ^ 2 = γ) :
    2 * s * D.Jtot + D.shearBudget γ / 2 ≤ (1 + D.μ - D.q) + γ * (1 + D.μ / 3 + D.q) :=
  D.toAxisymmetricData.master_bound_of_stab hγ hs2 (D.hstab_dir γ hγ)

/-- **Quantitative weighted shear bound.** The budget is controlled by the deficit. -/
theorem shearBudget_le_deficit (D : DirectedMOTSData) {γ s : ℝ} (hγ : 0 < γ) (hs2 : s ^ 2 = γ) :
    D.shearBudget γ ≤ 2 * ((1 + D.μ - D.q) + γ * (1 + D.μ / 3 + D.q) - 2 * s * D.Jtot) := by
  have := D.directed_master_bound hγ hs2
  linarith

/-- The main inequality holds for every direction `-ℓ + a k`, `a ≥ 0`. -/
theorem spin_charge_inequality (D : DirectedMOTSData) (hμ : -1 < D.μ) :
    D.Jtot ^ 2 + D.q ^ 2 ≤ (1 + D.μ) * (1 + D.μ / 3) + (2 / 3 : ℝ) * D.μ * D.q :=
  D.toNull.spin_charge_inequality hμ

/--
**Equality forces the weighted shear term to vanish.**
If equality holds in `J_tot² ≤ (1 + μ - q)(1 + μ/3 + q)`, then
`S = R₀² a (|χ^{(k)}|² + G(k,k))` vanishes identically on `[-1, 1]`.
-/
theorem equality_forces_S_zero (D : DirectedMOTSData) (hμ : -1 < D.μ)
    (heq : D.Jtot ^ 2 = (1 + D.μ - D.q) * (1 + D.μ / 3 + D.q)) :
    ∀ x ∈ Icc (-1 : ℝ) 1, D.S x = 0 := by
  have hq_nn : 0 ≤ D.q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA0_nn : 0 ≤ 1 + D.μ - D.q := sub_nonneg.mpr D.toNull.charge_bound
  have hB0_pos : 0 < 1 + D.μ / 3 + D.q := by linarith
  -- Step 1: the unweighted integral of `S` is nonpositive.
  have hint : (∫ x in (-1 : ℝ)..1, D.S x) ≤ 0 := by
    rcases eq_or_lt_of_le hA0_nn with hA0 | hA0
    · -- `1 + μ = q`: then `J_tot = 0`, and the budget is at most `2 γ B₀` for every `γ > 0`.
      have hJ : D.Jtot = 0 := by
        have : D.Jtot ^ 2 = 0 := by rw [heq, ← hA0]; ring
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      by_contra hpos
      replace hpos := not_le.mp hpos
      set I := ∫ x in (-1 : ℝ)..1, D.S x
      set γ := I / (4 * (1 + D.μ / 3 + D.q))
      have hγ : 0 < γ := by positivity
      have hb := D.directed_master_bound hγ (Real.sq_sqrt hγ.le)
      have hI := D.integral_S_le_budget hγ
      rw [hJ, ← hA0] at hb
      have hγB : γ * (1 + D.μ / 3 + D.q) = I / 4 := by
        have h4 : I / (4 * (1 + D.μ / 3 + D.q)) = I / 4 / (1 + D.μ / 3 + D.q) := by
          rw [div_div]
        simp only [γ]
        rw [h4]; exact div_mul_cancel₀ _ hB0_pos.ne'
      linarith
    · -- `1 + μ > q`: evaluate at the optimal `γ = A₀/B₀` with the sign of `J_tot`.
      set γ := (1 + D.μ - D.q) / (1 + D.μ / 3 + D.q)
      have hγ : 0 < γ := div_pos hA0 hB0_pos
      have hγB : γ * (1 + D.μ / 3 + D.q) = 1 + D.μ - D.q := div_mul_cancel₀ _ hB0_pos.ne'
      have hsq : (√γ * |D.Jtot|) ^ 2 = (1 + D.μ - D.q) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hγ.le, sq_abs, heq, ← mul_assoc, mul_comm γ, mul_assoc, hγB]
        ring
      have hval : √γ * |D.Jtot| = 1 + D.μ - D.q := by
        have h1 : 0 ≤ √γ * |D.Jtot| := by positivity
        nlinarith [sq_nonneg (√γ * |D.Jtot| - (1 + D.μ - D.q))]
      have hI := D.integral_S_le_budget hγ
      rcases le_or_gt 0 D.Jtot with hJ | hJ
      · have hb := D.directed_master_bound hγ (Real.sq_sqrt hγ.le)
        rw [abs_of_nonneg hJ] at hval
        nlinarith
      · have hb := D.directed_master_bound (s := -√γ) hγ
          (by rw [neg_sq]; exact Real.sq_sqrt hγ.le)
        rw [abs_of_neg hJ] at hval
        nlinarith
  -- Step 2: a continuous nonnegative function with nonpositive integral vanishes.
  intro x hx
  by_contra hne
  have hpos : 0 < D.S x := lt_of_le_of_ne (D.hS_nonneg x hx) (Ne.symm hne)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (-1 : ℝ)) (b := 1) (f := fun _ => (0 : ℝ)) (g := D.S) (by norm_num)
    continuousOn_const D.hS_cont (fun y hy => D.hS_nonneg y (Ioc_subset_Icc_self hy))
    ⟨x, hx, hpos⟩
  simp only [intervalIntegral.integral_zero] at hlt
  linarith

/--
**Rigidity of the shear under spacelike stability.** Write the extra term as
`S = a (|χ|² + G(k,k)) + T`, where `T = R₀² · 8π T^mat(ℓ,k) ≥ 0`. At equality `T` vanishes
identically, and the outgoing shear and `G(k,k)` vanish at every point where the stability
direction is spacelike (`a > 0`). Nothing is concluded where `a = 0`.
-/
theorem shear_zero_where_spacelike (D : DirectedMOTSData) (hμ : -1 < D.μ)
    (heq : D.Jtot ^ 2 = (1 + D.μ - D.q) * (1 + D.μ / 3 + D.q))
    {a shearSq Gkk T : ℝ → ℝ}
    (hS : ∀ x ∈ Icc (-1 : ℝ) 1, D.S x = a x * (shearSq x + Gkk x) + T x)
    (ha : ∀ x, 0 ≤ a x) (hshear : ∀ x, 0 ≤ shearSq x) (hG : ∀ x, 0 ≤ Gkk x)
    (hT : ∀ x, 0 ≤ T x) :
    ∀ x ∈ Icc (-1 : ℝ) 1, T x = 0 ∧ (0 < a x → shearSq x = 0 ∧ Gkk x = 0) := by
  intro x hx
  have h0 := D.equality_forces_S_zero hμ heq x hx
  rw [hS x hx] at h0
  have h1 : 0 ≤ a x * (shearSq x + Gkk x) :=
    mul_nonneg (ha x) (add_nonneg (hshear x) (hG x))
  have hTx : T x = 0 := by linarith [hT x]
  refine ⟨hTx, fun hpos => ?_⟩
  have h2 : a x * (shearSq x + Gkk x) = 0 := by linarith
  have hsum : shearSq x + Gkk x = 0 := (mul_eq_zero.mp h2).resolve_left hpos.ne'
  constructor <;> linarith [hshear x, hG x]

end DirectedMOTSData

/-! ### Part C: the past-null hypotheses do not see the shear -/

/-- Past-null stable data, viewed as stable in the direction `a = 0` (`S = 0`). -/
def AxisymmetricMOTSData.toDirected (D : AxisymmetricMOTSData) : DirectedMOTSData :=
  { D.toAxisymmetricData with
    S := fun _ => 0
    hS_cont := continuousOn_const
    hS_nonneg := fun _ _ => le_rfl
    hstab_dir := fun γ hγ => by simpa using D.hstab γ hγ }

/--
The extremal Reissner–Nordström–(A)dS horizon cross-section in the reduced variables:
round metric `f = 1 - x²`, no twist, `ψ_E = √(1+μ) x`, charge `q = 1 + μ`.
-/
def extremalRN (μ : ℝ) (hμ : -1 ≤ μ) : AxisymmetricMOTSData where
  μ := μ
  qE := √(1 + μ)
  qM := 0
  f := fun x => 1 - x ^ 2
  f' := fun x => -(2 * x)
  f'' := fun _ => -2
  ω := fun _ => 0
  ψE := fun x => √(1 + μ) * x
  ψE' := fun _ => √(1 + μ)
  ψB := fun _ => 0
  ψB' := fun _ => 0
  hf_pos := fun x hx => by nlinarith [hx.1, hx.2]
  hf_bdy_neg := by norm_num
  hf_bdy_pos := by norm_num
  hf'_bdy_neg := by norm_num
  hf'_bdy_pos := by norm_num
  hf_deriv := fun x _ => by
    have h : HasDerivAt (fun t : ℝ => t * t) (1 * x + x * 1) x := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have h2 := h.const_sub 1
    convert h2 using 1
    · funext t; ring
    · ring
  hf'_deriv := fun x _ => by
    have h := ((hasDerivAt_id' x).const_mul 2).neg
    convert h using 1
    ring
  hψE_deriv := fun x _ => by
    have h := (hasDerivAt_id' x).const_mul (√(1 + μ))
    convert h using 1
    ring
  hψB_deriv := fun x _ => hasDerivAt_const x 0
  hψE_bdy_neg := by ring
  hψE_bdy_pos := by ring
  hψB_bdy_neg := by norm_num
  hψB_bdy_pos := rfl
  hf_cont := by fun_prop
  hf''_cont := continuousOn_const
  hω_cont := continuousOn_const
  hψE_cont := by fun_prop
  hψE'_cont := continuousOn_const
  hψB_cont := continuousOn_const
  hψB'_cont := continuousOn_const
  hω_sq_div_f_int := by simp
  hstab := fun γ hγ => by
    have hψc : Continuous (psiTest γ) := Real.continuous_sqrt.comp (by fun_prop)
    have hdiv : Continuous fun x : ℝ => γ * x / psiTest γ x :=
      (by fun_prop : Continuous fun x : ℝ => γ * x).div hψc (fun x => (psiTest_pos hγ x).ne')
    have hsq : √(1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
    unfold AxisymmetricData.stabLHS AxisymmetricData.stabRHS
    have hL : (fun x : ℝ => ((0 : ℝ) ^ 2 / (1 - x ^ 2) + √(1 + μ) ^ 2 + (0 : ℝ) ^ 2)
        * (1 + γ * x ^ 2)) = fun x => (1 + μ) * (1 + γ * x ^ 2) := by
      funext x; simp [hsq]
    have hLc : ContinuousOn (fun x : ℝ => ((0 : ℝ) ^ 2 / (1 - x ^ 2) + √(1 + μ) ^ 2 + (0 : ℝ) ^ 2)
        * (1 + γ * x ^ 2)) (Icc (-1) 1) := by
      rw [hL]; fun_prop
    have hRc : ContinuousOn (fun x : ℝ => (1 - x ^ 2) * (γ * x / psiTest γ x) ^ 2
        - (1 / 2 : ℝ) * (-2) * (1 + γ * x ^ 2) + μ * (1 + γ * x ^ 2)) (Icc (-1) 1) := by
      have := hdiv
      fun_prop
    apply intervalIntegral.integral_mono_on (by norm_num) (intInt hLc) (intInt hRc)
    · intro x hx
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h2 : 0 ≤ (1 - x ^ 2) * (γ * x / psiTest γ x) ^ 2 := mul_nonneg h1 (sq_nonneg _)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
        add_zero, hsq]
      linarith

theorem extremalRN_charge (μ : ℝ) (hμ : -1 ≤ μ) : (extremalRN μ hμ).q = 1 + μ := by
  have hsq : √(1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  simp [AxisymmetricData.q, extremalRN, hsq]

theorem extremalRN_Jtot (μ : ℝ) (hμ : -1 ≤ μ) : (extremalRN μ hμ).Jtot = 0 := by
  simp [AxisymmetricData.Jtot, extremalRN]

/-- The extremal data saturate both the charge bound and the main inequality. -/
theorem extremalRN_equality (μ : ℝ) (hμ : -1 ≤ μ) :
    let D := extremalRN μ hμ
    D.Jtot ^ 2 = (1 + D.μ - D.q) * (1 + D.μ / 3 + D.q) := by
  intro D
  have h1 : D.q = 1 + μ := extremalRN_charge μ hμ
  have h2 : D.Jtot = 0 := extremalRN_Jtot μ hμ
  have h3 : D.μ = μ := rfl
  rw [h1, h2, h3]; ring

/--
**The past-null hypotheses admit equality with arbitrary shear.**
For every `μ > -1` there are data that are stable in the direction `a = 0`, saturate the
inequality, and whose term `S = a (|χ|² + G(k,k))` vanishes although the shear profile is an
arbitrary prescribed function: no hypothesis of the past-null problem involves it.
This is a statement about the reduced hypotheses only; the realization of such a sphere inside
an Einstein–Maxwell initial data set is Proposition "past-null counterexample" of the paper.
-/
theorem past_null_equality_with_shear (μ : ℝ) (hμ : -1 < μ) (shearSq : ℝ → ℝ) :
    ∃ D : DirectedMOTSData, D.μ = μ ∧
      D.Jtot ^ 2 = (1 + D.μ - D.q) * (1 + D.μ / 3 + D.q) ∧
      ∀ x, D.S x = (0 : ℝ) * (shearSq x + 0) := by
  refine ⟨(extremalRN μ hμ.le).toDirected, rfl, extremalRN_equality μ hμ.le, fun x => ?_⟩
  simp [AxisymmetricMOTSData.toDirected]

end KerrNewmanAdSMOTS
