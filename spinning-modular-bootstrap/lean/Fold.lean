import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith

namespace ModularTwelve
open Metric Complex Set
open scoped Topology

private theorem root_sq (z : ℂ) : z.sqrt^2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

private theorem root_mem {z w : ℂ} (hz : z ∈ ball 0 1) (hw : w^2=z) : w ∈ ball 0 1 := by
  have h := congrArg (fun v : ℂ => ‖v‖) hw
  simp only [norm_pow] at h
  simp only [Metric.mem_ball, dist_zero_right] at hz ⊢
  nlinarith [norm_nonneg w]

/-- An even holomorphic function on the disk descends through d ↦ d², including the
branch point. This gives a single analytic function on both sides of the fold. -/
theorem even_disk_descent (h : ℂ → ℂ) (ha : AnalyticOnNhd ℂ h (ball 0 1))
    (he : ∀ z ∈ ball 0 1, h (-z) = h z) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (ball 0 1) ∧
      ∀ z ∈ ball 0 1, ∀ w : ℂ, w^2 = z → H z = h w := by
  let H := fun z : ℂ => h z.sqrt
  have same (z : ℂ) (hz : z ∈ ball 0 1) (w : ℂ) (hw : w^2=z) : H z = h w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((root_sq z).trans hw.symm) with hh | hh
    · simp [H, hh]
    · simpa [H, hh] using he w (root_mem hz hw)
  refine ⟨H, ?_, same⟩
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mp
  constructor
  · intro z hz
    have hz0 : z ≠ 0 := hz.2
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz0 with hp | hp
    · exact ((ha _ (root_mem hz.1 (root_sq z))).differentiableAt.comp z
        (Complex.differentiableAt_sqrt hp)).differentiableWithinAt
    · let k := fun v : ℂ => Complex.I*(-v).sqrt
      have hk (v : ℂ) : (k v)^2=v := by simp [k, mul_pow, Complex.I_sq, root_sq]
      have hdk : DifferentiableAt ℂ k z :=
        ((Complex.differentiableAt_sqrt hp).comp z differentiableAt_id.neg).const_mul Complex.I
      have hd := (ha _ (root_mem hz.1 (hk z))).differentiableAt.comp z hdk
      apply hd.differentiableWithinAt.congr
      · exact fun v hv => same v hv.1 (k v) (hk v)
      · exact same z hz.1 (k z) (hk z)
  · have h0 : Complex.sqrt 0 ∈ ball (0 : ℂ) 1 := by simp
    exact (ha _ h0).continuousAt.comp (Complex.continuousAt_sqrt (Or.inl (by simp)))

end ModularTwelve
