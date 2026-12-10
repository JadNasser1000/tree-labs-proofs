module
public import Eq12.FiniteLayers
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section
noncomputable section
open scoped Classical ComplexConjugate
namespace Spriet.Eq12

variable {F : Type*} [CommGroup F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- Restrict a finite sum to an actual subgroup. -/
theorem sum_subgroup {M : Type*} [AddCommMonoid M] (H : Subgroup F) (f : F → M) :
    (∑ x, if x ∈ H then f x else 0) = ∑ x : H, f x := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subtype
  simp

omit [DecidableEq F] in
/-- Character orthogonality on a finite subgroup. -/
theorem sum_subgroup_character (H : Subgroup F) (χ : F →* Circle) :
    (∑ x : H, (χ x : ℂ)) = if χ ∈ annihilator H then (Fintype.card H : ℂ) else 0 := by
  by_cases h : χ ∈ annihilator H
  · simp [h,show ∀ x : H, χ x = 1 from fun x => h x x.property]
  · rw [ite_eq_right h]
    change ¬∀ s ∈ H, χ s = 1 at h
    push Not at h
    obtain ⟨t,ht,hn⟩ := h
    have he := Equiv.sum_comp (Equiv.mulLeft (⟨t,ht⟩ : H)) (fun z : H => (χ z : ℂ))
    change (∑ s : H, (χ (t * (s : F)) : ℂ)) = _ at he
    simp only [map_mul,Circle.coe_mul,← Finset.mul_sum] at he
    by_contra hne
    exact hn (Subtype.ext ((mul_eq_right₀ hne).mp he))

/-- The normalized finite coset packet. -/
def finitePacket (H : Subgroup F) (a : F) (η : F →* Circle) : EuclideanSpace ℂ F :=
  WithLp.toLp 2 (fun x => if a⁻¹*x ∈ H then (((Real.sqrt (Fintype.card H : ℝ))⁻¹ : ℝ) : ℂ) * (η x : ℂ) else 0)

omit [DecidableEq F] in
theorem finitePacket_unit (H : Subgroup F) (a : F) (η : F →* Circle) : ‖finitePacket H a η‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun x => ‖finitePacket H a η x‖^2)]
  have he (x : F) : ‖finitePacket H a η (a*x)‖^2 =
      if x ∈ H then (Fintype.card H : ℝ)⁻¹ else 0 := by
    by_cases h : x ∈ H <;> simp [finitePacket,h,inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  change (∑ x, ‖finitePacket H a η (a*x)‖^2) = _
  simp only [he,sum_subgroup,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_pow]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card H : ℝ) ≠ 0)

/-- The true finite rank-one orthogonal projector of a coset packet. -/
def packetProjector (H : Subgroup F) (a : F) (η : F →* Circle) : FinOp F :=
  let p := finitePacket H a η
  InnerProductSpace.rankOne ℂ p p

theorem packet_entry (H : Subgroup F) (a : F) (η : F →* Circle) (x d : F) (γ : F →* Circle) :
    entry (packetProjector H a η) x d * (γ d : ℂ) =
    if a⁻¹*x ∈ H ∧ d ∈ H then (Fintype.card H : ℂ)⁻¹ * ((γ*η⁻¹) d : ℂ) else 0 := by
  rw [entry,packetProjector,InnerProductSpace.rankOne_apply,inner_smul_right,
    EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right]
  by_cases hx : a⁻¹*x ∈ H
  · by_cases hd : d ∈ H
    · have hxd : a⁻¹*(x*d) ∈ H := by rw [← mul_assoc]; exact H.mul_mem hx hd
      have phase : conj (η x : ℂ) * (η x : ℂ) = 1 := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
      let r : ℝ := (Real.sqrt (Fintype.card H : ℝ))⁻¹
      have hs : (r : ℂ)^2 = (Fintype.card H : ℂ)⁻¹ := by
        rw [← Complex.ofReal_pow, show r^2 = (Fintype.card H : ℝ)⁻¹ by rw [show r = _ from rfl,inv_pow,Real.sq_sqrt (by positivity)],Complex.ofReal_inv,Complex.ofReal_natCast]
      change _ * _ * (γ d : ℂ) = _
      simp only [finitePacket,WithLp.ofLp_toLp,hx,hd,hxd,ite_true,and_self,map_one,one_mul,map_mul,
        Circle.coe_mul,Complex.conj_ofReal,MonoidHom.mul_apply,MonoidHom.inv_apply,Circle.coe_inv_eq_conj]
      calc
        _ = (r : ℂ)^2 * (conj (η x : ℂ) * (η x : ℂ)) * ((γ d : ℂ) * conj (η d : ℂ)) := by
          change (((r : ℂ) * (conj (η x : ℂ) * conj (η d : ℂ))) * ((r : ℂ) * (η x : ℂ))) * (γ d : ℂ) = _
          ring
        _ = _ := by rw [hs,phase,mul_one]
    · have hxd : a⁻¹*(x*d) ∉ H := by rw [← mul_assoc]; exact fun h => hd ((H.mul_mem_cancel_left hx).mp h)
      simp [finitePacket,hd,hxd]
  · simp [finitePacket,hx]

theorem packet_symbol (H : Subgroup F) (a : F) (η : F →* Circle) (x : F) (γ : F →* Circle) :
    finiteKD (packetProjector H a η) x γ =
      if a⁻¹*x ∈ H ∧ γ*η⁻¹ ∈ annihilator H then (Fintype.card F : ℂ)⁻¹ else 0 := by
  rw [finiteKD_rows]
  simp_rw [packet_entry]
  by_cases h : a⁻¹*x ∈ H
  · simp only [h,true_and,sum_subgroup,← Finset.mul_sum,sum_subgroup_character]
    by_cases k : γ*η⁻¹ ∈ annihilator H <;> simp [k,Fintype.card_ne_zero]
  · simp [h]

end Spriet.Eq12
