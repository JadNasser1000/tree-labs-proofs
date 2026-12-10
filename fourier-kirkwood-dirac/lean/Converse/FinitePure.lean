module
public import Eq12.LiftSymbol
public import Eq12.FiniteStates
public import Mathlib.Tactic.FieldSimp
@[expose] public section

noncomputable section
open InnerProductSpace
open scoped Classical ComplexConjugate
namespace Spriet.Eq12

variable {F : Type*} [CommGroup F] [Fintype F] [DecidableEq F]

private def coeff (v : F → ℂ) (γ : F →* Circle) : ℂ := ∑ j, conj (v j) * (γ j : ℂ)

omit [DecidableEq F] in
private theorem coeff_inj (u v : F → ℂ) (h : ∀ γ, coeff u γ = coeff v γ) : u = v := by
  funext x
  apply (starRingEnd ℂ).injective
  apply evaluation_independent.eq_coords_of_eq _ x
  funext γ
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coeff] using h γ

omit [DecidableEq F] in
private theorem coeff_translate (v : F → ℂ) (d : F) (γ : F →* Circle) :
    coeff (fun x => v (x*d)) γ = (γ d : ℂ)⁻¹ * coeff v γ := by
  unfold coeff
  rw [Finset.mul_sum,← Equiv.sum_comp (Equiv.mulRight d) (fun j => (γ d : ℂ)⁻¹ * (conj (v j) * (γ j : ℂ)))]
  apply Finset.sum_congr rfl
  intro j _
  change conj (v (j*d)) * (γ j : ℂ) = (γ d : ℂ)⁻¹ * (conj (v (j*d)) * (γ (j*d) : ℂ))
  rw [map_mul,Circle.coe_mul]
  field_simp

private theorem coeff_phase (v : EuclideanSpace ℂ F)
    (hq : ∀ x γ, 0 ≤ (finiteKD (rankOne ℂ v v) x γ).re ∧ (finiteKD (rankOne ℂ v v) x γ).im = 0)
    (x : F) (γ : F →* Circle) (hx : v x ≠ 0) (hg : coeff v γ ≠ 0) :
    (γ x : ℂ) = (v x / (‖v x‖ : ℂ)) * (coeff v γ / (‖coeff v γ‖ : ℂ)) := by
  let Q := finiteKD (rankOne ℂ v v) x γ
  obtain ⟨hr,hi⟩ := hq x γ
  have realQ : ((Q.re : ℝ) : ℂ) = Q := Complex.ext rfl (by exact hi.symm)
  have normQ : ‖Q‖ = Q.re := realQ ▸ Complex.norm_of_nonneg hr
  have factor : (Fintype.card F : ℂ) * Q = conj (γ x : ℂ) * (v x * coeff v γ) := by
    simpa [Q,coeff,map_sum,map_mul] using finiteKD_rank v v x γ
  have n := congrArg norm factor
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_conj,Circle.norm_coe,one_mul,normQ] at n
  have eqn : (γ x : ℂ) * ((‖v x‖ : ℂ) * (‖coeff v γ‖ : ℂ)) = v x * coeff v γ := by
    rw [← Complex.ofReal_mul,← n,Complex.ofReal_mul,Complex.ofReal_natCast,realQ,factor]
    rw [← Circle.coe_inv_eq_conj,Circle.coe_inv]
    field_simp
  field_simp [norm_ne_zero_iff.mpr hx,norm_ne_zero_iff.mpr hg] at eqn ⊢
  linear_combination eqn

/-- Finite pure KD-positive states are subgroup packets. Only finite Fourier
independence and positivity of the actual finite KD entries are used here. -/
theorem finite_pure_packet {B : FinOp F} (hB : B ∈ finitePure) :
    ∃ (H : Subgroup F) (a : F) (η : F →* Circle), B = packetProjector H a η := by
  obtain ⟨⟨_,_,hq⟩,v,hv,rfl⟩ := hB
  have hn : v ≠ 0 := by intro h; simp [h] at hv
  obtain ⟨a,ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! h
    exact hn (by ext x; exact h x)
  obtain ⟨η,hη⟩ : ∃ η, coeff v η ≠ 0 := by
    by_contra! h
    have he := coeff_inj v 0 (fun γ => by simpa [coeff] using h γ)
    exact ha (congrFun he a)
  let H : Subgroup F := ⨅ (γ : F →* Circle) (_ : coeff v γ ≠ 0), γ.eqLocus η
  have mem (d : F) : d ∈ H ↔ ∀ γ, coeff v γ ≠ 0 → γ d = η d := by simp only [H,Subgroup.mem_iInf]; rfl
  have support (x : F) (hx : v x ≠ 0) : a⁻¹*x ∈ H := by
    apply (mem _).mpr
    intro γ hg
    apply Subtype.ext
    simp only [map_mul,map_inv,Circle.coe_mul,Circle.coe_inv]
    rw [coeff_phase v hq a γ ha hg,coeff_phase v hq x γ hx hg,
      coeff_phase v hq a η ha hη,coeff_phase v hq x η hx hη]
    field_simp [ha,norm_ne_zero_iff.mpr ha,hg,hη,norm_ne_zero_iff.mpr hg,norm_ne_zero_iff.mpr hη]
  have equivariant (d : F) (hd : d ∈ H) (x : F) : v (x*d) = (η d : ℂ) * v x := by
    apply congrFun (coeff_inj (fun j => v (j*d)) (fun j => (η d : ℂ) * v j) ?_) x
    intro γ
    rw [coeff_translate]
    have e : coeff (fun j => (η d : ℂ) * v j) γ = (η d : ℂ)⁻¹ * coeff v γ := by
      simp [coeff,map_mul,← Circle.coe_inv_eq_conj,Finset.mul_sum,mul_assoc]
    rw [e]
    by_cases hg : coeff v γ = 0
    · simp [hg]
    · rw [(mem d).mp hd γ hg]
  let r : ℝ := (Real.sqrt (Fintype.card H : ℝ))⁻¹
  have hr : r ≠ 0 := by dsimp [r]; positivity
  let z : ℂ := v a / ((r : ℂ) * (η a : ℂ))
  have vector : v = z • finitePacket H a η := by
    ext x
    change v x = z * (if a⁻¹*x ∈ H then (r : ℂ) * (η x : ℂ) else 0)
    split
    · rename_i h
      have t := equivariant (a⁻¹*x) h a
      simp only [mul_inv_cancel_left,map_mul,map_inv,Circle.coe_mul,Circle.coe_inv] at t
      rw [t]
      dsimp [z]
      field_simp [hr]
    · rename_i h
      simp [not_imp_comm.mp (support x) h]
  have hz : ‖z‖ = 1 := by simpa [vector,norm_smul,finitePacket_unit] using hv
  refine ⟨H,a,η,?_⟩
  unfold packetProjector
  rw [vector]
  ext y : 1
  simp [rankOne_apply,smul_smul,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
end Spriet.Eq12
