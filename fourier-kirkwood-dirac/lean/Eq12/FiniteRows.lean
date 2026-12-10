module
public import Eq12.PeriodicCone

@[expose] public section
noncomputable section
open scoped Classical ComplexConjugate
namespace Spriet.Eq12

variable {F : Type*} [CommGroup F] [Fintype F] [DecidableEq F]
abbrev FinOp (F : Type*) [Fintype F] := EuclideanSpace ℂ F →L[ℂ] EuclideanSpace ℂ F

/-- Matrix entry at displacement d measured from row x. -/
def entry (B : FinOp F) (x d : F) : ℂ :=
  inner ℂ (EuclideanSpace.single x 1) (B (EuclideanSpace.single (x*d) 1))

omit [CommGroup F] in
/-- Expand a finite counting-space vector in the coordinate deltas. -/
theorem delta_expansion (v : EuclideanSpace ℂ F) :
    (∑ j, v j • EuclideanSpace.single j 1) = v := by
  ext i
  simp [Pi.single_apply,mul_ite]

/-- Spriet's finite row sum, with the positive character of the displacement. -/
theorem finiteKD_rows (B : FinOp F) (x : F) (γ : F →* Circle) :
    finiteKD B x γ = (Fintype.card F : ℂ)⁻¹ * ∑ d, entry B x d * (γ d : ℂ) := by
  let r : ℝ := (Real.sqrt (Fintype.card F : ℝ))⁻¹
  have hv (j : F) : fourierVector γ j = (r : ℂ) * (γ j : ℂ) := rfl
  have hs : (r : ℂ)^2 = (Fintype.card F : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, show r^2 = (Fintype.card F : ℝ)⁻¹ by rw [show r = _ from rfl,inv_pow,Real.sq_sqrt (by positivity)],Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [finiteKD,EuclideanSpace.inner_single_right,one_mul,hv, ← delta_expansion (fourierVector γ)]
  rw [map_sum,inner_sum,Finset.mul_sum,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft x).symm _ _ fun j => ?_
  change conj (↑r * (γ x : ℂ)) * inner ℂ (EuclideanSpace.single x 1) (B ((fourierVector γ j) • EuclideanSpace.single j 1)) =
    (Fintype.card F : ℂ)⁻¹ * (entry B x (x⁻¹*j) * (γ (x⁻¹*j) : ℂ))
  rw [map_smul,inner_smul_right,hv, ← hs]
  simp only [entry,mul_inv_cancel_left,map_mul,map_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.conj_ofReal]
  ring

omit [DecidableEq F] [Fintype F] in
/-- Dedekind independence and the circle-character separation in v4. -/
theorem evaluation_independent : LinearIndependent ℂ (fun d : F => fun γ : F →* Circle => (γ d : ℂ)) := by
  let e (d : F) : (F →* Circle) →* ℂ :=
    { toFun := fun γ => (γ d : ℂ), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have h : Function.Injective e := by
    intro a b he
    by_contra hn
    obtain ⟨γ,hγ⟩ := algebraic_circle_detects (a*b⁻¹) (fun k => hn (mul_inv_eq_one.mp k))
    have hab : γ a = γ b := Subtype.ext (DFunLike.congr_fun he γ)
    exact hγ (by simp [hab])
  exact (linearIndependent_monoidHom (F →* Circle) ℂ).comp e h

/-- Recover every matrix coefficient from equality of all finite KD coordinates. -/
theorem finiteKD_injective {A B : FinOp F} (h : ∀ x γ, finiteKD A x γ = finiteKD B x γ) : A = B := by
  have hab (x d : F) : entry A x d = entry B x d := by
    apply evaluation_independent.eq_coords_of_eq _ d
    funext γ
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have he := h x γ
    simpa only [finiteKD_rows,mul_right_inj' (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card F : ℂ) ≠ 0))] using he
  have hd (j : F) : A (EuclideanSpace.single j 1) = B (EuclideanSpace.single j 1) := by
    ext x
    have he := hab x (x⁻¹*j)
    simpa [entry,EuclideanSpace.inner_single_left] using he
  ext v : 1
  rw [← delta_expansion v]
  simp [hd]

/-- For a KD-real operator, conjugating a fixed row reverses its displacement. -/
theorem real_row {B : FinOp F} (hr : ∀ x γ, conj (finiteKD B x γ) = finiteKD B x γ) (x d : F) :
    conj (entry B x d⁻¹) = entry B x d := by
  apply evaluation_independent.eq_coords_of_eq _ d
  funext γ
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have h := hr x γ
  simp only [finiteKD_rows,map_mul,map_inv₀,map_natCast,map_sum] at h
  apply (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card F : ℂ) ≠ 0)))
  rw [← h]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv F) _ _ fun g => ?_
  change conj (entry B x g⁻¹) * (γ g : ℂ) = conj (entry B x g⁻¹) * conj (γ g⁻¹ : ℂ)
  rw [map_inv,Circle.coe_inv_eq_conj,Complex.conj_conj]

/-- Self-adjointness and KD reality give the cyclic position invariance of every row coefficient. -/
theorem entry_period {B : FinOp F} (hs : B.adjoint = B)
    (hr : ∀ x γ, conj (finiteKD B x γ) = finiteKD B x γ) (d x : F) (s : F) (hsd : s ∈ Subgroup.zpowers d) :
    entry B (x*s) d = entry B x d := by
  have step (z : F) : entry B (z*d) d = entry B z d := by
    rw [← real_row hr (z*d) d]
    simp only [entry,mul_inv_cancel_right]
    rw [inner_conj_symm]
    conv_lhs => arg 2; rw [← hs]
    exact B.adjoint_inner_left _ _
  let S : Subgroup F :=
    { carrier := {s | ∀ z, entry B (z*s) d = entry B z d}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb z => by rw [← mul_assoc,hb,ha]
      inv_mem' := fun {a} ha z => by simpa using (ha (z*a⁻¹)).symm }
  exact (Subgroup.zpowers_le.mpr (show d ∈ S from step) hsd) x

end Spriet.Eq12
