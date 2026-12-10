import Submean
import SlitRow

namespace ModularTwelve
open Real Set Complex Metric Filter MeasureTheory
open scoped Topology

private theorem ordered_cosh {l r : ℝ} (hl : 0≤l) (h : l<r) : Real.cosh (π*l)<Real.cosh (π*r) :=
  Real.cosh_strictMonoOn (mul_nonneg Real.pi_pos.le hl) (mul_nonneg Real.pi_pos.le (hl.trans h.le))
    (mul_lt_mul_of_pos_left h Real.pi_pos)

private theorem wall_inverse {s x : ℝ} (hs : 0≤s) (hx : s<x) :
    let v := Real.cosh (π*s)
    let y := boundaryCoord v x
    y^2 < 1 ∧ wallX v y = x := by
  let v := Real.cosh (π*s)
  let u := Real.cosh (π*x)
  let y := boundaryCoord v x
  have huv : v<u := ordered_cosh hs hx
  have hv : 1 ≤ v := Real.one_le_cosh _
  have hu : 0<u+1 := by linarith
  have hy : y^2=(u-v)/(u+1) := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr huv.le) hu.le)
  have h1 : y^2<1 := by rw [hy]; apply (div_lt_one hu).2; linarith
  refine ⟨h1,?_⟩
  have hd : 0<1-y^2 := sub_pos.mpr h1
  have ht : 1≤(v+y^2)/(1-y^2) := (le_div_iff₀ hd).2 (by nlinarith [sq_nonneg y])
  have hn : 0≤wallX v y := by
    unfold wallX
    apply div_nonneg _ Real.pi_pos.le
    exact Real.log_nonneg (ht.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have hrel := wallX_relation hv h1
  let w := Real.cosh (π*wallX v y)
  have hw : 0<w+1 := by dsimp [w]; positivity
  have h2 := (eq_div_iff hw.ne').1 hrel
  have h3 := (eq_div_iff hu.ne').1 hy
  have eq : w=u := by apply (mul_right_cancel₀ hd.ne' : w*(1-y^2)=u*(1-y^2) → w=u); linarith
  have hh := Real.cosh_strictMonoOn.injOn (mul_nonneg Real.pi_pos.le hn)
    (mul_nonneg Real.pi_pos.le (hs.trans hx.le)) eq
  exact mul_left_cancel₀ Real.pi_ne_zero hh

/-- The entire real slit for the actual geometric measure and an arbitrary bounded even
holomorphic strip function. Scaling g changes the lower cutoff of the logarithm. -/
theorem physical_slit_deficit {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip, g (-z)=g z) {M : ℝ} (hM : ∀ z ∈ unitStrip, ‖g z‖ ≤ M)
    {m s : ℝ} (hm : 0 ≤ m) (hms : m<s) :
    let K := Real.log (max 1 M)
    let D := fun x : ℝ => (K-clippedLog (g x))*slitKernel m s x
    IntegrableOn D (Ioi s) ∧ (∫ x in Ioi s, D x) ≤ K-clippedLog (g m) := by
  let K := Real.log (max 1 M)
  let D := fun x : ℝ => (K-clippedLog (g x))*slitKernel m s x
  let v := Real.cosh (π*s)
  let c := Real.cosh (π*m)
  let b := √((v-c)/(c+1))
  have hs := hm.trans hms.le
  have hv : 1 ≤ v := Real.one_le_cosh _
  have hc : 0<c := Real.cosh_pos _
  have hvc : c<v := ordered_cosh hm hms
  have hb : 0<b := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hvc) (by linarith))
  have bsq : b^2 = (v-c)/(c+1) := Real.sq_sqrt (by positivity)
  have gc : Continuous (fun x : ℝ => g (x : ℂ)) := continuous_iff_continuousAt.mpr
    fun x => (ha _ (by simp [unitStrip] : (x:ℂ) ∈ unitStrip)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have dl (x : ℝ) : 0 ≤ K-clippedLog (g x) ∧ K-clippedLog (g x) ≤ K := by
    have hl : clippedLog (g x) ≤ K := Real.log_le_log (by positivity : 0 < max 1 ‖g (x:ℂ)‖)
      (max_le_max_left 1 (hM _ (by simp [unitStrip])))
    exact ⟨sub_nonneg.mpr hl,sub_le_self _ (Real.log_nonneg (le_max_left _ _))⟩
  have hK : 0 ≤ K := Real.log_nonneg (le_max_left _ _)
  have hD : Measurable D := by
    have hlog : Measurable clippedLog := by unfold clippedLog; fun_prop
    have hk : Measurable (slitKernel m s) := by unfold slitKernel; fun_prop
    exact (measurable_const.sub (hlog.comp gc.measurable)).mul hk
  have hi : IntegrableOn D (Ioi s) := by
    apply ((row_majorant_mass hm hms).1.const_mul K).mono' hD.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    have hxc := ordered_cosh hm (hms.trans hx)
    have hk : 0≤slitKernel m s x := by unfold slitKernel; positivity
    change ‖(K-clippedLog (g x))*slitKernel m s x‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (dl x).1 hk)]
    exact mul_le_mul (dl x).2 (row_dom hm hms hx) hk hK
  refine ⟨hi,?_⟩
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi s hi (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop))
  filter_upwards [eventually_gt_atTop s] with R hR
  let Y := boundaryCoord v R
  have hY := (wall_inverse hs hR).1
  have y0 : 0 ≤ Y := Real.sqrt_nonneg _
  have y1 : Y<1 := by nlinarith
  have bound := truncated_wall_deficit ha he hM hv hb y0 y1 bsq
  have tr := right_wall_transport hm hms hR (fun y => K-clippedLog (g (wallX v y)))
  apply le_trans _ bound
  apply le_of_eq
  refine Eq.trans ?_ tr
  apply intervalIntegral.integral_congr_Ioo_of_le hR.le
  intro x hx
  change (K-clippedLog (g x))*slitKernel m s x = _
  exact congrArg (fun t : ℝ => (K-clippedLog (g t))*slitKernel m s x) (wall_inverse hs hx.1).2.symm

end ModularTwelve
