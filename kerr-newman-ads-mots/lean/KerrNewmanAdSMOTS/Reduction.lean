module
public import KerrNewmanAdSMOTS.Stability

/-!
# From a positive supersolution to the symmetrized stability inequality

`Core.lean` and `Stability.lean` take the reduced one-dimensional symmetrized stability
inequality (the paper's 1D stability inequality, with its lower bound by the eigenvalue and
weighted terms) as a hypothesis. This file derives it.

In canonical coordinates `q = R₀² (dx²/f + f dφ²)` on `[-1, 1]`, for an axisymmetric function
`ψ(x)` and rotation form `ω = ω_x dx + ω_φ dφ` with `ω_φ = f w`, the paper's stability
operator `L_a`, multiplied by `R₀²`, is the ordinary differential operator

`𝓛ψ = -(f ψ')' + 2 f ω_x ψ' + V ψ`,
`V = -½ f'' - f ω_x² - f w² + (f ω_x)' + μ - (ψE'² + ψB'²) - S`,

where `μ = -Λ R₀²`, `ψE' = R₀ E_⊥`, `ψB' = R₀ B_⊥`, and
`S = R₀² (8π T^mat(ℓ,k) + a (|χ^{(k)}|² + G(k,k))) ≥ 0`. This is `ReducedData.redOp`.

* `ReducedData.symmetrized_stability`: if `φ > 0` on `[-1, 1]` and `𝓛φ ≥ lam φ` on `(-1, 1)`,
  then for every `C¹` function `α`
  `∫ (f w² + ψE'² + ψB'²) α² + ∫ (lam + S) α² ≤ ∫ (f α'² - ½ f'' α² + μ α²)`.
  This is the paper's symmetrized stability inequality in reduced form. No sign of `μ` or of
  `lam` is used.
* `StableReducedData`: the data together with a positive `φ` and `lam ≥ 0` with `𝓛φ ≥ lam φ`
  (`lam = 0` is a positive supersolution, the paper's definition of "stably outermost in the
  direction `v_a`"; `lam = λ₁ R₀²` with `φ` the principal eigenfunction is the eigenvalue
  form).
* `StableReducedData.toDirected`: such data satisfy the hypotheses of `DirectedMOTSData`, so
  every theorem of `Core.lean` and `Stability.lean` applies.
* `StableReducedData.spin_charge_inequality`, `StableReducedData.charge_bound`: the main
  inequality and the charge bound with no stability inequality among the hypotheses.
* `extremalRNSuper`: the extremal Reissner–Nordström–(A)dS data satisfy these hypotheses with
  `φ = 1`, `lam = 0`, and attain the charge bound.

Scope. Not formalized: that `𝓛` is the first variation of the outgoing expansion (the
paper's formula for `L_a`) written in these coordinates, that is, the coordinate expressions
of `Δ`, `ω·D`, `div ω`, `|ω|²` and `R_Σ` and the identity
`G(k,ℓ) = Λ + E_⊥² + B_⊥² + 8π T^mat(ℓ,k)`; and the existence of a positive principal
eigenfunction (the equivalence of the eigenvalue and supersolution forms of stability).
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set intervalIntegral

namespace KerrNewmanAdSMOTS

/-- A function with a derivative at every point of `[-1, 1]` is continuous there. -/
lemma contOn_of_hasDerivAt {g g' : ℝ → ℝ}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x) : ContinuousOn g (Icc (-1) 1) :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt

/--
Axisymmetric sphere data in canonical area coordinates, normalized to `R₀² = 1`, including
the full rotation form (`ω = ωx dx + f w dφ`) and the nonnegative zeroth-order term `S`.
No stability hypothesis is included.
-/
structure ReducedData where
  μ : ℝ
  qE : ℝ
  qM : ℝ
  f : ℝ → ℝ
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  /-- Twist density: the azimuthal component of the rotation form is `ω_φ = f w`. -/
  w : ℝ → ℝ
  /-- Meridional component `ω_x` of the rotation form. -/
  ωx : ℝ → ℝ
  ωx' : ℝ → ℝ
  ψE : ℝ → ℝ
  ψE' : ℝ → ℝ
  ψB : ℝ → ℝ
  ψB' : ℝ → ℝ
  /-- `S = R₀² (8π T^mat(ℓ,k) + a (|χ^{(k)}|² + G(k,k)))`. -/
  S : ℝ → ℝ
  hf_pos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < f x
  hf_bdy_neg : f (-1) = 0
  hf_bdy_pos : f 1 = 0
  hf'_bdy_neg : f' (-1) = 2
  hf'_bdy_pos : f' 1 = -2
  hf_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x
  hf'_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f' (f'' x) x
  hf''_cont : ContinuousOn f'' (Icc (-1) 1)
  hw_cont : ContinuousOn w (Icc (-1) 1)
  hωx_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt ωx (ωx' x) x
  hωx'_cont : ContinuousOn ωx' (Icc (-1) 1)
  hψE_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt ψE (ψE' x) x
  hψB_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt ψB (ψB' x) x
  hψE'_cont : ContinuousOn ψE' (Icc (-1) 1)
  hψB'_cont : ContinuousOn ψB' (Icc (-1) 1)
  hψE_bdy_neg : ψE (-1) = -qE
  hψE_bdy_pos : ψE 1 = qE
  hψB_bdy_neg : ψB (-1) = -qM
  hψB_bdy_pos : ψB 1 = qM
  hS_cont : ContinuousOn S (Icc (-1) 1)
  hS_nonneg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ S x

namespace ReducedData

lemma hf_cont (D : ReducedData) : ContinuousOn D.f (Icc (-1) 1) := contOn_of_hasDerivAt D.hf_deriv

lemma hf'_cont (D : ReducedData) : ContinuousOn D.f' (Icc (-1) 1) :=
  contOn_of_hasDerivAt D.hf'_deriv

lemma hωx_cont (D : ReducedData) : ContinuousOn D.ωx (Icc (-1) 1) :=
  contOn_of_hasDerivAt D.hωx_deriv

lemma hψE_cont (D : ReducedData) : ContinuousOn D.ψE (Icc (-1) 1) :=
  contOn_of_hasDerivAt D.hψE_deriv

lemma hψB_cont (D : ReducedData) : ContinuousOn D.ψB (Icc (-1) 1) :=
  contOn_of_hasDerivAt D.hψB_deriv

/-- Dimensionless squared charge `q = 4π (Q_E² + Q_M²) / A`. -/
def q (D : ReducedData) : ℝ := D.qE ^ 2 + D.qM ^ 2

/-- Dimensionless total angular momentum `8π J_tot / A`, with `ω_φ = f w`. -/
def Jtot (D : ReducedData) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (D.f x * D.w x + (D.ψE x * D.ψB' x - D.ψB x * D.ψE' x))

/-- Zeroth-order coefficient of the reduced stability operator:
`½R_Σ - |ω|² + div ω - G(k,ℓ) - a (|χ|² + G(k,k))`, multiplied by `R₀²`. -/
def potential (D : ReducedData) (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * D.f'' x - D.f x * D.ωx x ^ 2 - D.f x * D.w x ^ 2
    + (D.f' x * D.ωx x + D.f x * D.ωx' x) + D.μ - (D.ψE' x ^ 2 + D.ψB' x ^ 2) - D.S x

/-- The reduced stability operator `𝓛ψ = -(f ψ')' + 2 f ω_x ψ' + V ψ`, with the derivatives
`ψ'`, `ψ''` supplied and `(f ψ')' = f' ψ' + f ψ''` expanded. -/
def redOp (D : ReducedData) (ψ ψ' ψ'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(D.f' x * ψ' x + D.f x * ψ'' x) + 2 * D.f x * D.ωx x * ψ' x + D.potential x * ψ x

/-- The expanded second-order term of `redOp` is the derivative of the flux `f ψ'`. -/
theorem hasDerivAt_flux (D : ReducedData) {ψ' ψ'' : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hψ' : HasDerivAt ψ' (ψ'' x) x) :
    HasDerivAt (fun t => D.f t * ψ' t) (D.f' x * ψ' x + D.f x * ψ'' x) x :=
  (D.hf_deriv x hx).mul hψ'

/-- The term `f' ω_x + f ω_x'` of `potential` is the derivative of `f ω_x` (the reduced
`div ω`). -/
theorem hasDerivAt_div_omega (D : ReducedData) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun t => D.f t * D.ωx t) (D.f' x * D.ωx x + D.f x * D.ωx' x) x :=
  (D.hf_deriv x hx).mul (D.hωx_deriv x hx)

/-- `potential` is the direction potential of `Stability.lean`, Part A, for the pointwise
coefficients `½R = -½f''`, `|ω|² = f ω_x² + f w²`, `div ω = (f ω_x)'`,
`G(k,ℓ) = -μ + ψE'² + ψB'² + m`, with `S = m + a (|χ|² + G(k,k))`. -/
theorem potential_eq_dirPotential (D : ReducedData) (x a m : ℝ) (P : StabilityJet)
    (hR : P.halfR = -(1 / 2 : ℝ) * D.f'' x)
    (hω : P.omegaSq = D.f x * D.ωx x ^ 2 + D.f x * D.w x ^ 2)
    (hdiv : P.divOmega = D.f' x * D.ωx x + D.f x * D.ωx' x)
    (hG : P.Gkl = -D.μ + (D.ψE' x ^ 2 + D.ψB' x ^ 2) + m)
    (hS : D.S x = m + a * (P.shearSq + P.Gkk)) :
    D.potential x = P.dirPotential a := by
  unfold potential StabilityJet.dirPotential StabilityJet.nullPotential
  rw [hR, hω, hdiv, hG, hS]
  ring

/--
**Symmetrized stability inequality, reduced form.**
If `φ > 0` on `[-1, 1]` satisfies `𝓛φ ≥ lam φ` on `(-1, 1)`, then for every `C¹` function `α`
the twist and Maxwell terms, plus the eigenvalue and nonnegative zeroth-order terms, are
bounded by the gradient, curvature and cosmological terms.
-/
theorem symmetrized_stability (D : ReducedData) {lam : ℝ} {φ φ' φ'' α α' : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < φ x)
    (hφ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt φ' (φ'' x) x)
    (hφ''c : ContinuousOn φ'' (Icc (-1) 1))
    (hsuper : ∀ x ∈ Ioo (-1 : ℝ) 1, lam * φ x ≤ D.redOp φ φ' φ'' x)
    (hα : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt α (α' x) x)
    (hα'c : ContinuousOn α' (Icc (-1) 1)) :
    (∫ x in (-1 : ℝ)..1, (D.f x * D.w x ^ 2 + D.ψE' x ^ 2 + D.ψB' x ^ 2) * α x ^ 2)
      + (∫ x in (-1 : ℝ)..1, (lam + D.S x) * α x ^ 2)
    ≤ ∫ x in (-1 : ℝ)..1,
        (D.f x * α' x ^ 2 - (1 / 2 : ℝ) * D.f'' x * α x ^ 2 + D.μ * α x ^ 2) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := uIcc_of_le hle
  have hfc := D.hf_cont
  have hf'c := D.hf'_cont
  have hf''c := D.hf''_cont
  have hwc := D.hw_cont
  have hωc := D.hωx_cont
  have hω'c := D.hωx'_cont
  have hEc := D.hψE'_cont
  have hBc := D.hψB'_cont
  have hSc := D.hS_cont
  have hαc : ContinuousOn α (Icc (-1) 1) := contOn_of_hasDerivAt hα
  have hφc : ContinuousOn φ (Icc (-1) 1) := contOn_of_hasDerivAt hφ
  have hφ'c : ContinuousOn φ' (Icc (-1) 1) := contOn_of_hasDerivAt hφ'
  have hφne : ∀ x ∈ Icc (-1 : ℝ) 1, φ x ≠ 0 := fun x hx => (hφ_pos x hx).ne'
  -- The logarithmic derivative `u = φ'/φ` and its derivative `u' = φ''/φ - u²`.
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, ∀ x, u x = φ' x / φ x := ⟨fun x => φ' x / φ x, fun _ => rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : ℝ → ℝ, ∀ x, u' x = φ'' x / φ x - u x ^ 2 :=
    ⟨fun x => φ'' x / φ x - u x ^ 2, fun _ => rfl⟩
  have hu_fun : u = fun x => φ' x / φ x := funext hu
  have huc : ContinuousOn u (Icc (-1) 1) := by
    rw [hu_fun]; exact hφ'c.div hφc hφne
  have hu'c : ContinuousOn u' (Icc (-1) 1) := by
    have e : u' = fun x => φ'' x / φ x - u x ^ 2 := funext hu'
    rw [e]; exact (hφ''c.div hφc hφne).sub (huc.pow 2)
  have hud : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt u (u' x) x := by
    intro x hx
    have hne := hφne x hx
    have h := (hφ' x hx).div (hφ x hx) hne
    have e : u' x = (φ'' x * φ x - φ' x * φ' x) / φ x ^ 2 := by
      rw [hu' x, hu x]; field_simp
    rw [e, hu_fun]
    exact h
  -- The reduced operator applied to `φ`, divided by `φ`.
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ → ℝ, ∀ x, T x =
      -(D.f' x * u x) - D.f x * (u' x + u x ^ 2) + 2 * D.f x * D.ωx x * u x + D.potential x :=
    ⟨_, fun _ => rfl⟩
  have hT : ∀ x ∈ Icc (-1 : ℝ) 1, D.redOp φ φ' φ'' x = φ x * T x := by
    intro x hx
    have hne := hφne x hx
    rw [hTdef x, hu' x, hu x]
    unfold redOp
    field_simp
    ring
  have hTlam : ∀ x ∈ Ioo (-1 : ℝ) 1, lam ≤ T x := by
    intro x hx
    have hxI : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
    have h := hsuper x hx
    rw [hT x hxI, mul_comm lam] at h
    exact le_of_mul_le_mul_left h (hφ_pos x hxI)
  -- The boundary flux `f (ω_x - u) α²` and its derivative.
  have hBd : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t => D.f t * (D.ωx t - u t) * α t ^ 2)
        (D.f' x * (D.ωx x - u x) * α x ^ 2 + D.f x * (D.ωx' x - u' x) * α x ^ 2
          + D.f x * (D.ωx x - u x) * (2 * α x * α' x)) x := by
    intro x hx; rw [huIcc] at hx
    have hα2 : HasDerivAt (fun t => α t ^ 2) (2 * α x * α' x) x := by
      have h := (hα x hx).mul (hα x hx)
      have e : (fun t => α t ^ 2) = fun t => α t * α t := by funext t; ring
      rw [e]
      convert h using 1
      ring
    have h1 := ((D.hf_deriv x hx).mul ((D.hωx_deriv x hx).sub (hud x hx))).mul hα2
    convert h1 using 1
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have hB'c : ContinuousOn
      (fun x => D.f' x * (D.ωx x - u x) * α x ^ 2 + D.f x * (D.ωx' x - u' x) * α x ^ 2
          + D.f x * (D.ωx x - u x) * (2 * α x * α' x)) (Icc (-1) 1) := by
    fun_prop
  have hFTC : ∫ x in (-1 : ℝ)..1,
      (D.f' x * (D.ωx x - u x) * α x ^ 2 + D.f x * (D.ωx' x - u' x) * α x ^ 2
          + D.f x * (D.ωx x - u x) * (2 * α x * α' x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hBd (intInt hB'c)]
    simp [D.hf_bdy_pos, D.hf_bdy_neg]
  -- The nonnegative part: `(T - lam) α²` plus the completed square.
  have hTc : ContinuousOn T (Icc (-1) 1) := by
    have e : T = fun x => -(D.f' x * u x) - D.f x * (u' x + u x ^ 2)
        + 2 * D.f x * D.ωx x * u x
        + (-(1 / 2 : ℝ) * D.f'' x - D.f x * D.ωx x ^ 2 - D.f x * D.w x ^ 2
          + (D.f' x * D.ωx x + D.f x * D.ωx' x) + D.μ - (D.ψE' x ^ 2 + D.ψB' x ^ 2) - D.S x) :=
      funext hTdef
    rw [e]
    fun_prop
  have hPc : ContinuousOn
      (fun x => (T x - lam) * α x ^ 2 + D.f x * (α x * u x - α' x - α x * D.ωx x) ^ 2)
      (Icc (-1) 1) := by
    fun_prop
  have hnn : 0 ≤ ∫ x in (-1 : ℝ)..1,
      ((T x - lam) * α x ^ 2 + D.f x * (α x * u x - α' x - α x * D.ωx x) ^ 2) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hle
      (intInt (continuousOn_const (c := (0 : ℝ)))) (intInt hPc) (fun x hx => by
        have h1 : 0 ≤ (T x - lam) * α x ^ 2 :=
          mul_nonneg (sub_nonneg.mpr (hTlam x hx)) (sq_nonneg _)
        have h2 : 0 ≤ D.f x * (α x * u x - α' x - α x * D.ωx x) ^ 2 :=
          mul_nonneg (D.hf_pos x hx).le (sq_nonneg _)
        linarith)
    simpa using h
  -- Pointwise identity: the integrand of the claim is the nonnegative part minus the flux.
  have hKc1 : ContinuousOn
      (fun x => D.f x * α' x ^ 2 - (1 / 2 : ℝ) * D.f'' x * α x ^ 2 + D.μ * α x ^ 2)
      (Icc (-1) 1) := by fun_prop
  have hKc2 : ContinuousOn
      (fun x => (D.f x * D.w x ^ 2 + D.ψE' x ^ 2 + D.ψB' x ^ 2) * α x ^ 2) (Icc (-1) 1) := by
    fun_prop
  have hKc3 : ContinuousOn (fun x => (lam + D.S x) * α x ^ 2) (Icc (-1) 1) := by fun_prop
  have hpt : (fun x => (D.f x * α' x ^ 2 - (1 / 2 : ℝ) * D.f'' x * α x ^ 2 + D.μ * α x ^ 2)
        - (D.f x * D.w x ^ 2 + D.ψE' x ^ 2 + D.ψB' x ^ 2) * α x ^ 2
        - (lam + D.S x) * α x ^ 2)
      = fun x => ((T x - lam) * α x ^ 2 + D.f x * (α x * u x - α' x - α x * D.ωx x) ^ 2)
        - (D.f' x * (D.ωx x - u x) * α x ^ 2 + D.f x * (D.ωx' x - u' x) * α x ^ 2
          + D.f x * (D.ωx x - u x) * (2 * α x * α' x)) := by
    funext x
    rw [hTdef x]
    unfold potential
    ring
  have hsplit :
      (∫ x in (-1 : ℝ)..1,
        (D.f x * α' x ^ 2 - (1 / 2 : ℝ) * D.f'' x * α x ^ 2 + D.μ * α x ^ 2))
      - (∫ x in (-1 : ℝ)..1, (D.f x * D.w x ^ 2 + D.ψE' x ^ 2 + D.ψB' x ^ 2) * α x ^ 2)
      - (∫ x in (-1 : ℝ)..1, (lam + D.S x) * α x ^ 2)
      = ∫ x in (-1 : ℝ)..1,
        ((T x - lam) * α x ^ 2 + D.f x * (α x * u x - α' x - α x * D.ωx x) ^ 2) := by
    rw [← intervalIntegral.integral_sub (intInt hKc1) (intInt hKc2),
      ← intervalIntegral.integral_sub ((intInt hKc1).sub (intInt hKc2)) (intInt hKc3),
      hpt, intervalIntegral.integral_sub (intInt hPc) (intInt hB'c), hFTC, sub_zero]
  linarith

/-- The reduced data as `AxisymmetricData` of `Core.lean`, with `ω_φ = f w`. -/
def toAxisymmetricData (D : ReducedData) : AxisymmetricData where
  μ := D.μ
  qE := D.qE
  qM := D.qM
  f := D.f
  f' := D.f'
  f'' := D.f''
  ω := fun x => D.f x * D.w x
  ψE := D.ψE
  ψE' := D.ψE'
  ψB := D.ψB
  ψB' := D.ψB'
  hf_pos := D.hf_pos
  hf_bdy_neg := D.hf_bdy_neg
  hf_bdy_pos := D.hf_bdy_pos
  hf'_bdy_neg := D.hf'_bdy_neg
  hf'_bdy_pos := D.hf'_bdy_pos
  hf_deriv := D.hf_deriv
  hf'_deriv := D.hf'_deriv
  hψE_deriv := D.hψE_deriv
  hψB_deriv := D.hψB_deriv
  hψE_bdy_neg := D.hψE_bdy_neg
  hψE_bdy_pos := D.hψE_bdy_pos
  hψB_bdy_neg := D.hψB_bdy_neg
  hψB_bdy_pos := D.hψB_bdy_pos
  hf_cont := D.hf_cont
  hf''_cont := D.hf''_cont
  hω_cont := D.hf_cont.mul D.hw_cont
  hψE_cont := D.hψE_cont
  hψE'_cont := D.hψE'_cont
  hψB_cont := D.hψB_cont
  hψB'_cont := D.hψB'_cont
  hω_sq_div_f_int := by
    have e : (fun x => (D.f x * D.w x) ^ 2 / D.f x) = fun x => D.f x * D.w x ^ 2 := by
      funext x
      by_cases h : D.f x = 0
      · simp [h]
      · field_simp
    rw [e]
    exact intInt (D.hf_cont.mul (D.hw_cont.pow 2))

end ReducedData

/--
Reduced data that are stable in the direction `-ℓ + a k`: there is a positive function `φ`
on `[-1, 1]` and a number `lam ≥ 0` with `𝓛φ ≥ lam φ` on `(-1, 1)`.
-/
structure StableReducedData extends ReducedData where
  lam : ℝ
  hlam : 0 ≤ lam
  φ : ℝ → ℝ
  φ' : ℝ → ℝ
  φ'' : ℝ → ℝ
  hφ_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < φ x
  hφ_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt φ (φ' x) x
  hφ'_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt φ' (φ'' x) x
  hφ''_cont : ContinuousOn φ'' (Icc (-1) 1)
  /-- `𝓛φ ≥ lam φ` on the open interval. -/
  hsuper : ∀ x ∈ Ioo (-1 : ℝ) 1, lam * φ x ≤ toReducedData.redOp φ φ' φ'' x

namespace StableReducedData

/-- The symmetrized stability inequality on `ψ = √(1 + γ x²)`, in the form assumed in
`Stability.lean`, with zeroth-order term `lam + S`. -/
theorem stab_psiTest (D : StableReducedData) {γ : ℝ} (hγ : 0 < γ) :
    D.toReducedData.toAxisymmetricData.stabLHS γ
      + (∫ x in (-1 : ℝ)..1, (D.lam + D.S x) * (1 + γ * x ^ 2))
    ≤ D.toReducedData.toAxisymmetricData.stabRHS γ := by
  have hα'c : ContinuousOn (fun x => γ * x / psiTest γ x) (Icc (-1 : ℝ) 1) := by
    have hq : ContinuousOn (fun x : ℝ => 1 + γ * x ^ 2) (Icc (-1) 1) := by fun_prop
    exact (continuousOn_const.mul continuousOn_id).div hq.sqrt
      (fun x _ => (psiTest_pos hγ x).ne')
  have h := D.toReducedData.symmetrized_stability (lam := D.lam) D.hφ_pos D.hφ_deriv D.hφ'_deriv
    D.hφ''_cont D.hsuper (α := psiTest γ) (α' := fun x => γ * x / psiTest γ x)
    (fun x _ => hasDerivAt_psiTest hγ x) hα'c
  simp only [psiTest_sq hγ] at h
  unfold AxisymmetricData.stabLHS AxisymmetricData.stabRHS
  have e : (fun x => ((D.toReducedData.toAxisymmetricData).ω x ^ 2
          / (D.toReducedData.toAxisymmetricData).f x
        + (D.toReducedData.toAxisymmetricData).ψE' x ^ 2
        + (D.toReducedData.toAxisymmetricData).ψB' x ^ 2) * (1 + γ * x ^ 2))
      = fun x => (D.f x * D.w x ^ 2 + D.ψE' x ^ 2 + D.ψB' x ^ 2) * (1 + γ * x ^ 2) := by
    funext x
    show ((D.f x * D.w x) ^ 2 / D.f x + D.ψE' x ^ 2 + D.ψB' x ^ 2) * (1 + γ * x ^ 2) = _
    by_cases hf0 : D.f x = 0
    · simp [hf0]
    · congr 2
      field_simp
  rw [e]
  exact h

/-- Stable reduced data satisfy the hypotheses of `DirectedMOTSData`, with the zeroth-order
term `lam + S`. Every theorem of `Core.lean` and `Stability.lean` therefore applies. -/
def toDirected (D : StableReducedData) : DirectedMOTSData :=
  { D.toReducedData.toAxisymmetricData with
    S := fun x => D.lam + D.S x
    hS_cont := continuousOn_const.add D.hS_cont
    hS_nonneg := fun x hx => add_nonneg D.hlam (D.hS_nonneg x hx)
    hstab_dir := fun _ hγ => D.stab_psiTest hγ }

/--
**Charge bound from a positive supersolution**: `q ≤ 1 + μ`, i.e.
`4π (Q_E² + Q_M²) ≤ A (1 - Λ A / (4π))`.
-/
theorem charge_bound (D : StableReducedData) : D.q ≤ 1 + D.μ :=
  D.toDirected.toNull.charge_bound

/--
**Main inequality from a positive supersolution.** For `μ > -1` (`Λ A < 4π`):
`J_tot² + q² ≤ (1 + μ)(1 + μ/3) + (2/3) μ q`. No stability inequality is assumed; the
hypotheses are the pole conditions, the regularity of the data, the pole gauge of the
potentials, and a positive `φ` with `𝓛φ ≥ lam φ`, `lam ≥ 0`.
-/
theorem spin_charge_inequality (D : StableReducedData) (hμ : -1 < D.μ) :
    D.Jtot ^ 2 + D.q ^ 2 ≤ (1 + D.μ) * (1 + D.μ / 3) + (2 / 3 : ℝ) * D.μ * D.q :=
  D.toDirected.spin_charge_inequality hμ

/-- **Quantitative bound.** For `s² = γ > 0`, the weighted
eigenvalue and zeroth-order terms are controlled by the deficit. -/
theorem stability_budget_le_deficit (D : StableReducedData) {γ s : ℝ} (hγ : 0 < γ)
    (hs2 : s ^ 2 = γ) :
    (∫ x in (-1 : ℝ)..1, (D.lam + D.S x) * (1 + γ * x ^ 2))
      ≤ 2 * ((1 + D.μ - D.q) + γ * (1 + D.μ / 3 + D.q) - 2 * s * D.Jtot) :=
  D.toDirected.shearBudget_le_deficit hγ hs2

/-- **Equality forces marginal stability and the vanishing of the zeroth-order term.**
If equality holds in `J_tot² ≤ (1 + μ - q)(1 + μ/3 + q)`, then `lam = 0` and `S ≡ 0`. -/
theorem equality_forces (D : StableReducedData) (hμ : -1 < D.μ)
    (heq : D.Jtot ^ 2 = (1 + D.μ - D.q) * (1 + D.μ / 3 + D.q)) :
    D.lam = 0 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, D.S x = 0 := by
  have h := D.toDirected.equality_forces_S_zero hμ heq
  have h0 : ∀ x ∈ Icc (-1 : ℝ) 1, D.lam + D.S x = 0 := h
  have hlam : D.lam = 0 := by
    have h1 := h0 0 (by constructor <;> norm_num)
    have h2 := D.hS_nonneg 0 (by constructor <;> norm_num)
    linarith [D.hlam]
  refine ⟨hlam, fun x hx => ?_⟩
  have := h0 x hx
  linarith

end StableReducedData

/--
The extremal Reissner–Nordström–(A)dS horizon cross-section as stable reduced data: round
metric `f = 1 - x²`, no rotation form, `ψ_E = √(1+μ) x`, and the constant function `φ = 1`,
for which `𝓛φ = 0`. The hypotheses of `StableReducedData` are therefore satisfiable.
-/
def extremalRNSuper (μ : ℝ) (hμ : -1 ≤ μ) : StableReducedData where
  μ := μ
  qE := √(1 + μ)
  qM := 0
  f := fun x => 1 - x ^ 2
  f' := fun x => -(2 * x)
  f'' := fun _ => -2
  w := fun _ => 0
  ωx := fun _ => 0
  ωx' := fun _ => 0
  ψE := fun x => √(1 + μ) * x
  ψE' := fun _ => √(1 + μ)
  ψB := fun _ => 0
  ψB' := fun _ => 0
  S := fun _ => 0
  hf_pos := fun x hx => by nlinarith [hx.1, hx.2]
  hf_bdy_neg := by norm_num
  hf_bdy_pos := by norm_num
  hf'_bdy_neg := by norm_num
  hf'_bdy_pos := by norm_num
  hf_deriv := fun x _ => by
    have h : HasDerivAt (fun t : ℝ => t * t) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have h2 := h.const_sub 1
    convert h2 using 1
    · funext t; ring
    · ring
  hf'_deriv := fun x _ => by
    have h := ((hasDerivAt_id' x).const_mul 2).neg
    convert h using 1
    ring
  hf''_cont := continuousOn_const
  hw_cont := continuousOn_const
  hωx_deriv := fun x _ => hasDerivAt_const x 0
  hωx'_cont := continuousOn_const
  hψE_deriv := fun x _ => by
    have h := (hasDerivAt_id' x).const_mul (√(1 + μ))
    convert h using 1
    ring
  hψB_deriv := fun x _ => hasDerivAt_const x 0
  hψE'_cont := continuousOn_const
  hψB'_cont := continuousOn_const
  hψE_bdy_neg := by ring
  hψE_bdy_pos := by ring
  hψB_bdy_neg := by norm_num
  hψB_bdy_pos := rfl
  hS_cont := continuousOn_const
  hS_nonneg := fun _ _ => le_rfl
  lam := 0
  hlam := le_rfl
  φ := fun _ => 1
  φ' := fun _ => 0
  φ'' := fun _ => 0
  hφ_pos := fun _ _ => one_pos
  hφ_deriv := fun x _ => hasDerivAt_const x 1
  hφ'_deriv := fun x _ => hasDerivAt_const x 0
  hφ''_cont := continuousOn_const
  hsuper := fun x _ => by
    have hsq : √(1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
    simp [ReducedData.redOp, ReducedData.potential, hsq]

/-- The extremal data attain the charge bound `q ≤ 1 + μ` of
`StableReducedData.charge_bound`. -/
theorem extremalRNSuper_charge (μ : ℝ) (hμ : -1 ≤ μ) : (extremalRNSuper μ hμ).q = 1 + μ := by
  have hsq : √(1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  simp [ReducedData.q, extremalRNSuper, hsq]

/-- For the extremal data the reduced operator annihilates `φ = 1`: marginal stability. -/
theorem extremalRNSuper_redOp (μ : ℝ) (hμ : -1 ≤ μ) (x : ℝ) :
    (extremalRNSuper μ hμ).toReducedData.redOp (fun _ => 1) (fun _ => 0) (fun _ => 0) x = 0 := by
  have hsq : √(1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  simp [ReducedData.redOp, ReducedData.potential, extremalRNSuper, hsq]

end KerrNewmanAdSMOTS
