module
public import Converse.FinitePure
public import Converse.PrimeReduction
@[expose] public section

noncomputable section
open Set InnerProductSpace MeasureTheory
open scoped Classical
namespace Spriet.Compact12
open Eq12

/-- A finite density and sign tests just on the discrete subgroup packets
certify the finite input of the LCA reduction. -/
theorem separator_of_packet_tests {F : Type*} [CommGroup F] [Fintype F] [DecidableEq F]
    (B : FinOp F) (hB : B ∈ finiteStates)
    (L : FinOp F →L[ℝ] ℝ) (positive : 0 < L B)
    (tests : ∀ (H : Subgroup F) (a : F) (η : F →* Circle), L (packetProjector H a η) ≤ 0) :
    HasFiniteSeparator F := by
  refine ⟨B,hB,L,positive,?_⟩
  intro v hq
  by_cases hv : v = 0
  · simp [hv]
  let c := ‖v‖⁻¹
  let w := (c : ℂ) • v
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hw : ‖w‖ = 1 := by simp [w,c,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he : rankOne ℂ w w = (c^2) • rankOne ℂ v v := by
    simpa only [Real.sqrt_sq hc.le] using Global.weighted_atom (c^2) (sq_nonneg _) v
  have hp : rankOne ℂ w w ∈ finitePure := by
    refine ⟨⟨isPositive_rankOne_self w,?_,?_⟩,w,hw,rfl⟩
    · simp [trace_rankOne,inner_self_eq_norm_sq_to_K,hw]
    · intro x γ
      have eqn : finiteKD (rankOne ℂ w w) x γ = ((c^2 : ℝ) : ℂ) * finiteKD (rankOne ℂ v v) x γ := by
        rw [he]
        simpa only [Fintype.sum_unique] using finiteKD_sum (fun _ : Unit => c^2) (fun _ => rankOne ℂ v v) x γ
      rw [eqn]
      obtain ⟨hr,hi⟩ := hq x γ
      simpa only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hi,zero_mul,
        mul_zero,sub_zero,add_zero,and_true] using mul_nonneg (sq_nonneg c) hr
  obtain ⟨H,a,η,eqn⟩ := finite_pure_packet hp
  have h := tests H a η
  rw [← eqn,he,map_smul,smul_eq_mul] at h
  exact nonpos_of_mul_nonpos_right h (sq_pos_of_pos hc)

end Spriet.Compact12
