module
public import KerrNewmanAdSMOTS.Stability

/-!
# The time-symmetric counterexample to the shear clause under past-null stability

Setting. Time-symmetric (`K = 0`) Einstein–Maxwell initial data with cosmological constant `Λ`,
`h = dr² + b² e^{2u} q̂`, where `q̂(r)` is a family of metrics on `S²` with `det q̂ = det Ω`
(`Ω` the unit round metric), `q̂(0) = Ω`, and `∂_r q̂(0) = 2σ/b²` trace-free; electric field
`E = (Q e^{-2u}/b²) ∂_r`, `B = 0`, and `Q² = b² (1 - Λ b²)`. The sphere `Σ = {r = 0}` is round
of radius `b`, minimal, with `ω = 0` and outgoing shear `χ^{(k)} = σ/√2`.

This file checks the algebra of that construction and the two stability statements in the
axisymmetric class, with `x = cos θ ∈ [-1, 1]` and `Δ_{S²} ψ = ((1 - x²) ψ')'`:

* `nullPotential_zero`, `charge_saturation`, `main_equality`: the potential of `L_{-ℓ}`
  vanishes on `Σ` for every shear, and `Σ` saturates the charge bound and the main inequality;
* `hamiltonian_iff`, `kov_initial`: the Hamiltonian constraint is the Kovalevskaya-form
  equation `u_rr = kovRHS`, with initial value `u_rr = -S/4`;
* `supersolution_is_harmonic`: `L_{-ℓ} = -Δ` is marginally stable (`λ₁ = 0`);
* `no_positive_supersolution`, `spacelike_unstable`: `L_ν = -Δ - |χ^{(k)}|²` has no positive
  supersolution when the shear is not identically zero, so `Σ` is strictly unstable in the
  spacelike direction.

Scope: the existence of the analytic solution `u` (Cauchy–Kovalevskaya) and of the maximal
development (Choquet-Bruhat) are classical theorems that are cited in the paper and are not
formalized here; neither is the derivation of the curvature formula `scalarCurvature`.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set intervalIntegral

namespace KerrNewmanAdSMOTS.TimeSymmetric

/-! ### Algebra on the initial sphere -/

/-- Stability coefficients on `Σ = {r = 0}`: `R_Σ = 2/b²`, `ω = 0`,
`G(k,ℓ) = Λ + E_⊥² = Λ + Q²/b⁴`, `G(k,k) = 0` (radial electric field), shear `|χ^{(k)}|²`. -/
def initialJet (b Λ Q shearSq : ℝ) : StabilityJet :=
  { halfR := 1 / b ^ 2, omegaSq := 0, divOmega := 0, Gkl := Λ + Q ^ 2 / b ^ 4,
    shearSq := shearSq, Gkk := 0 }

/-- The potential of the past-null operator vanishes, whatever the shear: `L_{-ℓ} = -Δ`. -/
theorem nullPotential_zero {b Λ Q : ℝ} (hb : 0 < b) (hQ : Q ^ 2 = b ^ 2 * (1 - Λ * b ^ 2))
    (shearSq : ℝ) : (initialJet b Λ Q shearSq).nullPotential = 0 := by
  simp only [StabilityJet.nullPotential, initialJet]
  rw [hQ]; field_simp; ring

/-- The potential in the direction `-ℓ + a k` is `-a |χ^{(k)}|²`. -/
theorem dirPotential_eq {b Λ Q : ℝ} (hb : 0 < b) (hQ : Q ^ 2 = b ^ 2 * (1 - Λ * b ^ 2))
    (a shearSq : ℝ) : (initialJet b Λ Q shearSq).dirPotential a = -(a * shearSq) := by
  have h := nullPotential_zero hb hQ shearSq
  simp only [StabilityJet.dirPotential, h]
  simp [initialJet]

/-- Charge saturation `q = 1 + μ` with `μ = -Λ A/(4π) = -Λ b²`, `q = 4π Q²/A = Q²/b²`. -/
theorem charge_saturation {b Λ Q : ℝ} (hb : 0 < b) (hQ : Q ^ 2 = b ^ 2 * (1 - Λ * b ^ 2)) :
    Q ^ 2 / b ^ 2 = 1 + -(Λ * b ^ 2) := by
  rw [hQ]; field_simp; ring

/-- Equality in the main inequality (`J = 0`). -/
theorem main_equality {b Λ Q : ℝ} (hb : 0 < b) (hQ : Q ^ 2 = b ^ 2 * (1 - Λ * b ^ 2)) :
    (0 : ℝ) ^ 2 = (1 + -(Λ * b ^ 2) - Q ^ 2 / b ^ 2) * (1 + -(Λ * b ^ 2) / 3 + Q ^ 2 / b ^ 2) := by
  rw [charge_saturation hb hQ]; ring

/-! ### The Hamiltonian constraint in Kovalevskaya form -/

/-- Scalar curvature of `h = dr² + b² e^{2u} q̂` with `det q̂` independent of `r`:
`R_h = e^{-2u} (R_q̂ - 2 Δ_q̂ u)/b² - 4 u_rr - 6 u_r² - S`, `S = ¼ |∂_r q̂|²_q̂`. -/
def scalarCurvature (b u ur urr lapu Rhat S : ℝ) : ℝ :=
  exp (-(2 * u)) * (Rhat - 2 * lapu) / b ^ 2 - 4 * urr - 6 * ur ^ 2 - S

/-- Right side of the constraint solved for `u_rr`. -/
def kovRHS (b Λ Q u ur lapu Rhat S : ℝ) : ℝ :=
  (1 / 4) * (exp (-(2 * u)) * (Rhat - 2 * lapu) / b ^ 2 - 6 * ur ^ 2 - S - 2 * Λ
    - 2 * (Q ^ 2 * exp (-(4 * u)) / b ^ 4))

/-- The Hamiltonian constraint `R_h = 2Λ + 2|E|²` is exactly `u_rr = kovRHS`. -/
theorem hamiltonian_iff (b Λ Q u ur urr lapu Rhat S : ℝ) :
    scalarCurvature b u ur urr lapu Rhat S = 2 * Λ + 2 * (Q ^ 2 * exp (-(4 * u)) / b ^ 4)
      ↔ urr = kovRHS b Λ Q u ur lapu Rhat S := by
  unfold scalarCurvature kovRHS
  constructor <;> intro h <;> linarith

/-- With the data `u = u_r = 0` on the unit-curvature sphere (`R_q̂ = 2`), the constraint
gives `u_rr = -S/4` at `r = 0`. -/
theorem kov_initial {b Λ Q : ℝ} (hb : 0 < b) (hQ : Q ^ 2 = b ^ 2 * (1 - Λ * b ^ 2)) (S : ℝ) :
    kovRHS b Λ Q 0 0 0 2 S = -S / 4 := by
  unfold kovRHS
  rw [hQ]
  simp only [mul_zero, neg_zero, exp_zero]
  field_simp
  ring

/-! ### Stability in the axisymmetric class -/

/-- `∫ Δψ = 0` on the sphere, in the coordinate `x`: `F = ((1 - x²) ψ')'`. -/
lemma integral_laplacian {ψ' F : ℝ → ℝ}
    (hF : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t => (1 - t ^ 2) * ψ' t) (F x) x)
    (hFc : ContinuousOn F (Icc (-1) 1)) : ∫ x in (-1 : ℝ)..1, F x = 0 := by
  have hu : uIcc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := uIcc_of_le (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hF x (hu ▸ hx)) (intInt hFc)]
  norm_num

/--
**Past-null marginal stability.** For `L_{-ℓ} = -Δ` every supersolution is a solution:
`-Δψ ≥ 0` forces `Δψ = 0`. Since `ψ = 1` solves `L_{-ℓ} ψ = 0`, the principal eigenvalue is `0`.
-/
theorem supersolution_is_harmonic {ψ' F : ℝ → ℝ}
    (hF : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t => (1 - t ^ 2) * ψ' t) (F x) x)
    (hFc : ContinuousOn F (Icc (-1) 1))
    (hsuper : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ -F x) :
    ∀ x ∈ Icc (-1 : ℝ) 1, F x = 0 := by
  intro x hx
  by_contra hne
  have hneg : F x < 0 := lt_of_le_of_ne (by linarith [hsuper x hx]) hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (-1 : ℝ)) (b := 1) (f := F) (g := fun _ => (0 : ℝ)) (by norm_num)
    hFc continuousOn_const
    (fun y hy => by linarith [hsuper y (Ioc_subset_Icc_self hy)]) ⟨x, hx, hneg⟩
  rw [integral_laplacian hF hFc] at hlt
  simp at hlt

/-- The constant function is a positive solution of `L_{-ℓ} ψ = -Δψ = 0`. -/
theorem constant_null_solution (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - t ^ 2) * (0 : ℝ)) 0 x := by
  simpa using hasDerivAt_const x (0 : ℝ)

/--
**Spacelike instability.** Let `V ≥ 0` be continuous and positive somewhere on `[-1, 1]`
(`V = |χ^{(k)}|²`). Then `L_ν = -Δ - V` has no positive supersolution: the sphere is not
stably outermost in the spacelike direction.
-/
theorem no_positive_supersolution {V ψ ψ' F : ℝ → ℝ}
    (hV : ContinuousOn V (Icc (-1) 1)) (hV0 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ V x)
    (hVne : ∃ c ∈ Icc (-1 : ℝ) 1, 0 < V c)
    (hψc : ContinuousOn ψ (Icc (-1) 1)) (hψpos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < ψ x)
    (hF : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t => (1 - t ^ 2) * ψ' t) (F x) x)
    (hFc : ContinuousOn F (Icc (-1) 1))
    (hsuper : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ -F x - V x * ψ x) : False := by
  have hVψ : ContinuousOn (fun x => V x * ψ x) (Icc (-1) 1) := hV.mul hψc
  obtain ⟨c, hc, hVc⟩ := hVne
  have hpos : (∫ _ in (-1 : ℝ)..1, (0 : ℝ)) < ∫ x in (-1 : ℝ)..1, V x * ψ x :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      continuousOn_const hVψ
      (fun y hy => mul_nonneg (hV0 y (Ioc_subset_Icc_self hy))
        (hψpos y (Ioc_subset_Icc_self hy)).le)
      ⟨c, hc, mul_pos hVc (hψpos c hc)⟩
  have hnn : 0 ≤ ∫ x in (-1 : ℝ)..1, (-F x - V x * ψ x) :=
    intervalIntegral.integral_nonneg (by norm_num) hsuper
  have hFi : IntervalIntegrable (fun x => -F x) volume (-1) 1 := intInt hFc.neg
  rw [intervalIntegral.integral_sub hFi (intInt hVψ), intervalIntegral.integral_neg,
    integral_laplacian hF hFc] at hnn
  simp only [intervalIntegral.integral_zero] at hpos
  linarith

/-- The explicit shear profile `|χ^{(k)}|² = p²`, `p = c (1 - x²) = c sin²θ`. -/
def shearProfile (c x : ℝ) : ℝ := c * (1 - x ^ 2)

/-- **The explicit counterexample is spacelike-unstable** for every amplitude `c ≠ 0`. -/
theorem spacelike_unstable {c : ℝ} (hc : c ≠ 0) {ψ ψ' F : ℝ → ℝ}
    (hψc : ContinuousOn ψ (Icc (-1) 1)) (hψpos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < ψ x)
    (hF : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t => (1 - t ^ 2) * ψ' t) (F x) x)
    (hFc : ContinuousOn F (Icc (-1) 1))
    (hsuper : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ -F x - shearProfile c x ^ 2 * ψ x) : False := by
  refine no_positive_supersolution (V := fun x => shearProfile c x ^ 2) ?_
    (fun x _ => sq_nonneg _) ⟨0, by norm_num, ?_⟩ hψc hψpos hF hFc hsuper
  · unfold shearProfile; fun_prop
  · have : shearProfile c 0 = c := by simp [shearProfile]
    rw [this]; positivity

/-- The past-null potential is blind to the same profile: for every amplitude the operator
`L_{-ℓ}` on `Σ` is `-Δ`. -/
theorem past_null_blind {b Λ Q : ℝ} (hb : 0 < b) (hQ : Q ^ 2 = b ^ 2 * (1 - Λ * b ^ 2))
    (c x : ℝ) : (initialJet b Λ Q (shearProfile c x ^ 2)).nullPotential = 0 :=
  nullPotential_zero hb hQ _

end KerrNewmanAdSMOTS.TimeSymmetric
