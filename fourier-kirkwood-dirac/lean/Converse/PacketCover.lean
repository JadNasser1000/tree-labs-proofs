module
public import Converse.PacketTests
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

noncomputable section
open InnerProductSpace
open scoped Classical ComplexConjugate ComplexOrder
namespace Spriet.Compact12
open Eq12

private theorem subtract_rank_positive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {I : Type*} [Fintype I] (w : I → E) (c : I → ℂ) (v : E)
    (hv : v = ∑ j, c j • w j) (K : ℝ) (hK : ∑ j, ‖c j‖^2 ≤ K) :
    (K • (∑ j, rankOne ℂ (w j) (w j)) - rankOne ℂ v v).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  have quad (u : E) : inner ℂ (rankOne ℂ u u x) x = ((‖inner ℂ u x‖^2 : ℝ) : ℂ) := by
    rw [rankOne_apply,inner_smul_left,Complex.conj_mul',Complex.ofReal_pow]
  have he : inner ℂ ((K • (∑ j, rankOne ℂ (w j) (w j)) - rankOne ℂ v v) x) x =
      ((K * (∑ j, ‖inner ℂ (w j) x‖^2) - ‖inner ℂ v x‖^2 : ℝ) : ℂ) := by
    change inner ℂ (((K : ℂ) • (∑ j, rankOne ℂ (w j) (w j)) - rankOne ℂ v v) x) x = _
    simp only [sub_apply,smul_apply,inner_sub_left,inner_smul_left,Complex.conj_ofReal,
      _root_.sum_apply,sum_inner,quad,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum]
  rw [he]
  change _ = _ ∧ 0 ≤ K * (∑ j, ‖inner ℂ (w j) x‖^2) - ‖inner ℂ v x‖^2
  refine ⟨rfl,sub_nonneg.mpr ?_⟩
  have normle : ‖inner ℂ v x‖ ≤ ∑ j, ‖c j‖ * ‖inner ℂ (w j) x‖ := by
    rw [hv,sum_inner]
    simpa [inner_smul_left,norm_mul] using norm_sum_le (Finset.univ : Finset I) (fun j => inner ℂ (c j • w j) x)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun j => ‖c j‖) (fun j => ‖inner ℂ (w j) x‖)
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr normle).trans (cs.trans (mul_le_mul_of_nonneg_right hK (by positivity)))

/-- An explicit density from a zero-score packet cover. The coefficient bound
gives operator positivity and coordinate coverage gives finite KD positivity. -/
theorem separator_of_packet_cover {F : Type*} [CommGroup F] [Fintype F] [DecidableEq F]
    {I : Type*} [Fintype I] [Nonempty I] (H : I → Subgroup F) (a : I → F) (η : I → F →* Circle)
    (V : Subgroup F) (b : F) (ξ : F →* Circle) (L : FinOp F →L[ℝ] ℝ)
    (sign : ∀ (S : Subgroup F) (s : F) (γ : F →* Circle), 0 ≤ L (packetProjector S s γ))
    (zero : ∀ i, L (packetProjector (H i) (a i) (η i)) = 0) (gap : 0 < L (packetProjector V b ξ))
    (cover : ∀ x (γ : F →* Circle), ∃ i, (a i)⁻¹*x ∈ H i ∧ γ*(η i)⁻¹ ∈ annihilator (H i))
    (c : I → ℂ) (expand : finitePacket V b ξ = ∑ i, c i • finitePacket (H i) (a i) (η i))
    (K : ℝ) (hK : 1 < K) (coefficients : ∑ i, ‖c i‖^2 ≤ K) : HasFiniteSeparator F := by
  let P := fun i => packetProjector (H i) (a i) (η i)
  let D := packetProjector V b ξ
  let M := K • (∑ i, P i) - D
  let t := K * (Fintype.card I : ℝ) - 1
  have ht : 0 < t := by
    have h : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    dsimp [t]
    nlinarith [mul_nonneg (show 0 ≤ K by linarith) (sub_nonneg.mpr h)]
  have pos : M.IsPositive := subtract_rank_positive _ c _ expand K coefficients
  have traceP (i) : LinearMap.trace ℂ _ (P i).toLinearMap = 1 := (packet_pure (H i) (a i) (η i)).1.2.1
  have traceD : LinearMap.trace ℂ _ D.toLinearMap = 1 := (packet_pure V b ξ).1.2.1
  have tr : LinearMap.trace ℂ _ M.toLinearMap = (t : ℂ) := by
    change LinearMap.trace ℂ _ ((K : ℂ) • (∑ i, P i).toLinearMap - D.toLinearMap) = _
    simp [ContinuousLinearMap.toLinearMap_sum,map_sum,traceP,traceD,t]
  have kd (x) (γ : F →* Circle) : finiteKD M x γ = (K : ℂ) * ∑ i, finiteKD (P i) x γ - finiteKD D x γ := by
    have sub (A B : FinOp F) : finiteKD (A-B) x γ = finiteKD A x γ - finiteKD B x γ := by
      simp only [finiteKD,sub_apply,inner_sub_right,mul_sub]
    change finiteKD (K • (∑ i, P i) - D) x γ = _
    rw [sub,Finset.smul_sum,finiteKD_sum (fun _ : I => K) P,Finset.mul_sum]
  let R := t⁻¹ • M
  have density : R ∈ finiteStates := by
    refine ⟨pos.smul_of_nonneg (show 0 ≤ ((t⁻¹ : ℝ) : ℂ) from Complex.zero_le_real.mpr (inv_nonneg.mpr ht.le)),?_,?_⟩
    · change LinearMap.trace ℂ _ (((t⁻¹ : ℝ) : ℂ) • M.toLinearMap) = 1
      rw [map_smul,tr,smul_eq_mul,Complex.ofReal_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
    · intro x γ
      let q := (Fintype.card F : ℝ)⁻¹
      have hp (i) : finiteKD (P i) x γ = ((if (a i)⁻¹*x ∈ H i ∧ γ*(η i)⁻¹ ∈ annihilator (H i) then q else 0 : ℝ) : ℂ) := by
        rw [show P i = _ from rfl,packet_symbol]; split <;> simp_all [q]
      let f (i : I) : ℝ := if (a i)⁻¹*x ∈ H i ∧ γ*(η i)⁻¹ ∈ annihilator (H i) then q else 0
      have q0 : 0 ≤ q := by dsimp [q]; positivity
      have hf (i : I) : 0 ≤ f i := by dsimp [f]; split <;> first | exact q0 | rfl
      obtain ⟨j,hj⟩ := cover x γ
      have hsum : q ≤ ∑ i, f i := by
        simpa only [show f j = q from ite_eq_left hj] using Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ j)
      let g : ℝ := if b⁻¹*x ∈ V ∧ γ*ξ⁻¹ ∈ annihilator V then q else 0
      have hg : g ≤ q := by dsimp [g]; split <;> first | rfl | exact q0
      have eD : finiteKD D x γ = (g : ℂ) := by
        change finiteKD (packetProjector V b ξ) x γ = _
        rw [packet_symbol]; dsimp [g]; split <;> simp_all [q]
      have eR : finiteKD R x γ = (((t⁻¹ * (K * ∑ i, f i - g)) : ℝ) : ℂ) := by
        have hs := finiteKD_sum (fun _ : Unit => t⁻¹) (fun _ => M) x γ
        simp only [Fintype.sum_unique] at hs
        rw [show finiteKD R x γ = _ from hs,kd,eD]
        simp only [hp,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_sum,f]
      rw [eR,Complex.ofReal_re,Complex.ofReal_im]
      exact ⟨mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hg.trans (hsum.trans
        (le_mul_of_one_le_left (q0.trans hsum) hK.le)))),rfl⟩
  apply separator_of_packet_tests R density (-L)
  · change 0 < -(L (t⁻¹ • (K • (∑ i, P i) - D)))
    simp [map_smul,map_sub,map_sum,P,zero,D,ht,gap]
  · intro S s γ
    exact neg_nonpos.mpr (sign S s γ)

end Spriet.Compact12
