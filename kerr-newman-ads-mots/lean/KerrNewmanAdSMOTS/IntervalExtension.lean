module
public import KerrNewmanAdSMOTS.RadialSmooth
public import Mathlib.Topology.Order.ProjIcc
/-! Extension with any prescribed finite differentiability from a closed
real interval. Extend the highest derivative continuously by clipping and
integrate back to recover every lower derivative on the interval. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.IntervalExtension
open Set MeasureTheory
open scoped ContDiff

theorem extend {a b : ℝ} (hab : a < b) (k : Nat) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ k f (Icc a b)) : ∃ g : ℝ → ℝ, ContDiff ℝ k g ∧ EqOn g f (Icc a b) := by
  induction k generalizing f with
  | zero =>
    let g (x : ℝ) := f (projIcc a b hab.le x)
    have hc : Continuous (fun x : Icc a b => f x) := continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
    refine ⟨g,contDiff_zero.mpr (hc.comp continuous_projIcc),fun x hx => ?_⟩
    simp [g,projIcc_of_mem _ hx]
  | succ k ih =>
    have ud := uniqueDiffOn_Icc hab
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin ud] at hf
    obtain ⟨h,hh,he⟩ := ih _ hf.2.2
    let g (x : ℝ) := f a + ∫ t in a..x, h t
    have dg (x : ℝ) : HasDerivAt g (h x) x :=
      ((hh.continuous.integral_hasStrictDerivAt a x).hasDerivAt).const_add _
    refine ⟨g,?_,fun x hx => ?_⟩
    · rw [Nat.cast_succ,contDiff_succ_iff_deriv]
      exact ⟨fun x => (dg x).differentiableAt,by simp,(funext fun x => (dg x).deriv).symm ▸ hh⟩
    · have inner (t : ℝ) (ht : t ∈ Ioo a x) : HasDerivAt f (h t) t := by
        have ht' : t ∈ Ioo a b := ⟨ht.1,ht.2.trans_le hx.2⟩
        have hmem := Ioo_subset_Icc_self ht'
        rw [he hmem]
        exact (hf.1 t hmem).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
      have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hf.1.continuousOn.mono (Icc_subset_Icc_right hx.2)) inner (hh.continuous.intervalIntegrable _ _)
      simp [g,ft]

end KerrNewmanAdSMOTS.IntervalExtension
