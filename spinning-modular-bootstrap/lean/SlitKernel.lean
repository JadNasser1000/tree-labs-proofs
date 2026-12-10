import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

namespace ModularTwelve
open Real Set MeasureTheory

noncomputable def betaWeight (c u v : ℝ) := 1 / √((v-c)*(u-v))

/-- Includes the two improper endpoints. -/
theorem beta_mass (c u : ℝ) (h : c < u) :
    (∫ v in c..u, betaWeight c u v) = π := by
  let P (v : ℝ) := arcsin ((2*v-u-c)/(u-c))
  have hD := sub_pos.mpr h
  have hc : Continuous P := by unfold P; fun_prop
  have deriv (v : ℝ) (hv : v ∈ Ioo c u) : HasDerivAt P (betaWeight c u v) v := by
    let t := (2*v-u-c)/(u-c)
    have ht : -1 < t := (lt_div_iff₀ hD).2 (by linarith [hv.1])
    have ht' : t < 1 := (div_lt_iff₀ hD).2 (by linarith [hv.2])
    have hquad : 1-t^2 = (2/(u-c))^2 * ((v-c)*(u-v)) := by
      dsimp [t]; field_simp; ring
    have hroot : √(1-t^2) = 2/(u-c) * √((v-c)*(u-v)) := by
      rw [hquad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hin : HasDerivAt (fun y : ℝ => (2*y-u-c)/(u-c)) (2/(u-c)) v := by
      simpa using (((((hasDerivAt_id v).const_mul 2).sub_const u).sub_const c).div_const (u-c))
    have hh := (Real.hasDerivAt_arcsin (x:=t) ht.ne' ht'.ne).comp v hin
    change HasDerivAt P ((1/√(1-t^2)) * (2/(u-c))) v at hh
    rw [hroot] at hh
    convert hh using 1
    unfold betaWeight
    field_simp
  have hint : IntervalIntegrable (betaWeight c u) volume c u := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hc.continuousOn
    · simpa [min_eq_left h.le, max_eq_right h.le] using deriv
    · intro v _; unfold betaWeight; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hc.continuousOn deriv hint]
  have hu : (2*u-u-c)/(u-c) = 1 := by field_simp; ring
  have hcl : (2*c-u-c)/(u-c) = -1 := by field_simp; ring
  simp [P, hu, hcl, arcsin_one]

noncomputable def slitKernel (m s x : ℝ) :=
  let c := cosh (π*m)
  let v := cosh (π*s)
  let u := cosh (π*x)
  √((v-c)*(c+1)*(u-1)) / ((u-c)*√(u-v))

private theorem cosh_order {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    cosh (π*a) < cosh (π*b) := by
  rw [cosh_lt_cosh, abs_of_nonneg (mul_nonneg pi_pos.le ha),
    abs_of_nonneg (mul_nonneg pi_pos.le (ha.trans hab.le))]
  exact mul_lt_mul_of_pos_left hab pi_pos

/-- The square-root singularities in the physical slit density are dominated by a beta density. -/
theorem slit_pointwise {m s x : ℝ} (hm : 0 ≤ m) (hms : m < s) (hsx : s < x) :
    slitKernel m s x ≤ sinh (π*s) * betaWeight (cosh (π*m)) (cosh (π*x)) (cosh (π*s)) := by
  let c := cosh (π*m)
  let v := cosh (π*s)
  let u := cosh (π*x)
  have hc : 1 ≤ c := one_le_cosh _
  have hcv : c < v := cosh_order hm hms
  have hvu : v < u := cosh_order (hm.trans hms.le) hsx
  have hsinh : 0 ≤ sinh (π*s) := sinh_nonneg_iff.mpr (mul_nonneg pi_pos.le (hm.trans hms.le))
  have iden : sinh (π*s)^2 = (v-1)*(v+1) := by dsimp [v]; nlinarith [cosh_sq_sub_sinh_sq (π*s)]
  have h1 : (v-c)*(u-1) ≤ (u-c)*(v-1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hvu.le)]
  have h2 : (v-c)*(c+1) ≤ (u-c)*(v+1) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hc1 : 0 ≤ c+1 := by linarith
  have hv1 : 0 ≤ v-1 := by linarith
  have hu1 : 0 ≤ u-1 := by linarith
  have huc := sub_pos.mpr (hcv.trans hvu)
  have hvc := sub_pos.mpr hcv
  have hprod := mul_le_mul h1 h2 (mul_nonneg hvc.le hc1) (mul_nonneg huc.le hv1)
  have r1 := Real.sq_sqrt (show 0 ≤ (v-c)*(c+1)*(u-1) by positivity)
  have r2 := Real.sq_sqrt (sub_nonneg.mpr hcv.le)
  have rr : √((v-c)*(c+1)*(u-1))*√(v-c) ≤ (u-c)*sinh (π*s) := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr (hcv.trans hvu).le) hsinh)
    rw [mul_pow, mul_pow, r1, r2, iden]
    nlinarith only [hprod]
  change √((v-c)*(c+1)*(u-1))/((u-c)*√(u-v)) ≤ sinh (π*s)*(1/√((v-c)*(u-v)))
  rw [Real.sqrt_mul (sub_nonneg.mpr hcv.le)]
  have hv : 0 < √(v-c) := Real.sqrt_pos.2 (sub_pos.mpr hcv)
  have hu : 0 < √(u-v) := Real.sqrt_pos.2 (sub_pos.mpr hvu)
  rw [mul_one_div, div_le_div_iff₀ (mul_pos huc hu) (mul_pos hv hu)]
  nlinarith only [mul_le_mul_of_nonneg_right rr hu.le]

/-- The beta change of variables in the actual slit-height coordinate. -/
theorem slit_majorant_mass {m x : ℝ} (hm : 0 ≤ m) (hmx : m < x) :
    (∫ s in m..x, sinh (π*s)*betaWeight (cosh (π*m)) (cosh (π*x)) (cosh (π*s))) = 1 := by
  let f := fun s : ℝ => cosh (π*s)
  let w := betaWeight (f m) (f x)
  have hf (s : ℝ) : HasDerivAt f (π*sinh (π*s)) s := by
    simpa [f, mul_comm] using (((hasDerivAt_id s).const_mul π).cosh)
  have hchange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g:=w) (f:=f) (f':= fun s => π*sinh (π*s)) (a:=m) (b:=x)
    (by unfold f; fun_prop)
    (fun s _ => hf s) (fun s hs => mul_nonneg pi_pos.le (sinh_nonneg_iff.mpr
      (mul_nonneg pi_pos.le (hm.trans (by simpa [min_eq_left hmx.le] using hs.1.le)))))
  rw [show (∫ v in f m..f x, w v) = π from beta_mass _ _ (cosh_order hm hmx)] at hchange
  have hmul : π * (∫ s in m..x, sinh (π*s)*w (f s)) = π := by
    rw [← intervalIntegral.integral_const_mul]
    convert hchange using 1
    apply intervalIntegral.integral_congr
    intro s _
    change π*(sinh (π*s)*w (f s))=w (f s)*(π*sinh (π*s))
    ring
  apply (mul_left_cancel₀ pi_pos.ne' (by simpa only [mul_one] using hmul : π*_ = π*1))

/-- Integration includes the slit-tip singularity. -/
theorem slit_mass {m x : ℝ} (hm : 0 ≤ m) (hmx : m < x) :
    IntervalIntegrable (fun s => slitKernel m s x) volume m x ∧
    (∫ s in m..x, slitKernel m s x) ≤ 1 := by
  let M (s : ℝ) := sinh (π*s)*betaWeight (cosh (π*m)) (cosh (π*x)) (cosh (π*s))
  have hval : (∫ s in m..x, M s) = 1 := slit_majorant_mass hm hmx
  have hi := intervalIntegral.intervalIntegrable_of_integral_ne_zero (hval.trans_ne one_ne_zero)
  have hp {s : ℝ} (hs : s ∈ Ioo m x) : 0 ≤ slitKernel m s x := by
    unfold slitKernel
    have hu := cosh_order hm hmx
    positivity
  have hk : IntervalIntegrable (fun s => slitKernel m s x) volume m x := by
    apply hi.mono_fun'
    · have : Measurable (fun s => slitKernel m s x) := by unfold slitKernel; fun_prop
      exact this.aestronglyMeasurable
    · rw [uIoc_of_le hmx.le, ← restrict_Ioo_eq_restrict_Ioc]
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro s hs
      simp only [Real.norm_eq_abs, abs_of_nonneg (hp hs)]
      exact slit_pointwise hm hs.1 hs.2
  exact ⟨hk, (intervalIntegral.integral_mono_on_of_le_Ioo hmx.le hk hi
    (fun _ hs => slit_pointwise hm hs.1 hs.2)).trans_eq hval⟩

end ModularTwelve
