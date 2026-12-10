import Subcritical

namespace ModularTwelve
open Real Set MeasureTheory Filter
open scoped Topology

private theorem ord {m s : ℝ} (hm : 0≤m) (hs : m<s) : cosh (π*m)<cosh (π*s) :=
  cosh_strictMonoOn (mul_nonneg pi_pos.le hm) (mul_nonneg pi_pos.le (hm.trans hs.le))
    (mul_lt_mul_of_pos_left hs pi_pos)

private theorem kernel_pos {m s x : ℝ} (hm : 0≤m) (hms : m<s) (hsx : s<x) : 0≤slitKernel m s x := by
  have h := sub_pos.mpr (ord hm (hms.trans hsx))
  unfold slitKernel
  positivity

/-- Exact harmonic mass of the two slits in physical coordinates. -/
theorem physical_row_mass {m s : ℝ} (hm : 0≤m) (hms : m<s) :
    IntegrableOn (slitKernel m s) (Ioi s) ∧
    (∫ x in Ioi s,slitKernel m s x)=(2/π)*arctan (1/slitHeight s m) := by
  let b := slitHeight s m
  let v := cosh (π*s)
  have hb : 0<b := sqrt_pos.2 (div_pos (sub_pos.mpr (ord hm hms)) (by positivity))
  have mi : IntegrableOn (slitKernel m s) (Ioi s) := by
    apply (row_majorant_mass hm hms).1.mono' (by apply Measurable.aestronglyMeasurable; unfold slitKernel; fun_prop)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    rw [Real.norm_of_nonneg (kernel_pos hm hms hx)]
    exact row_dom hm hms hx
  have cont : Continuous (cauchy b) := by
    unfold cauchy; fun_prop (disch := first | positivity | intro y; positivity)
  have lim := ((intervalIntegral.continuous_primitive (μ:=volume) cont.intervalIntegrable 0).continuousAt
    (x:=1)).tendsto.comp (boundary_coord_tendsto v)
  have row : Tendsto (fun R : ℝ => ∫ x in s..R,slitKernel m s x) atTop (𝓝 (∫ y in (0:ℝ)..1,cauchy b y)) := by
    apply lim.congr'
    filter_upwards [eventually_gt_atTop s] with R hR
    simpa [b,v,slitHeight,Function.comp_def] using (right_wall_transport hm hms hR (fun _ => (1:ℝ))).symm
  refine ⟨mi,(tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi s mi tendsto_id) row).trans ?_⟩
  change _ = 2/π*arctan (1/b)
  have E : (∫ y in (0:ℝ)..1,cauchy b y)= (2*b/π)*(∫ y in (0:ℝ)..1,1/(b^2+y^2)) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [cauchy,div_mul_eq_div_div]
    ring
  rw [E,cauchy_weight_mass hb]
  field_simp

/-- The factor q≥2 in the arithmetic argument yields a fixed, uniform negative loss. -/
theorem arithmetic_physical_loss {m s q : ℝ} (hm : 0≤m) (hms : m<s)
    (hs : s≤criticalSlit) (hq : 2≤q) : q*slitPotential s m+2*m ≤ -s := by
  have hs0 := hm.trans_lt hms
  let b := slitHeight s m
  have hb : 0<b := sqrt_pos.2 (div_pos (sub_pos.mpr (ord hm hms)) (by positivity))
  have hcv := critical_slit_value.2
  have hc : cosh (π*criticalSlit)=3 := by
    have H := cosh_two_mul (π*criticalSlit/2)
    rw [show 2*(π*criticalSlit/2)=π*criticalSlit by ring,hcv] at H
    have K := cosh_sq_sub_sinh_sq (π*criticalSlit/2)
    rw [hcv] at K
    linarith
  have hv : cosh (π*s) ≤ 3 := by
    rw [←hc]
    exact cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le hs0.le) (mul_nonneg pi_pos.le critical_slit_value.1.le)
      (mul_le_mul_of_nonneg_left hs pi_pos.le)
  have hb1 : b≤1 := Real.sqrt_le_one.2 ((div_le_one (by positivity)).2 (by linarith [one_le_cosh (π*m)]))
  have al : π/4 ≤ arctan (1/b) := by
    rw [←Real.arctan_one]
    exact Real.arctan_mono ((le_div_iff₀ hb).2 (by linarith))
  have mass := physical_row_mass hm hms
  have half : (1/2:ℝ)≤∫ x in Ioi s,slitKernel m s x := by
    rw [mass.2]
    change _ ≤ 2/π*arctan (1/b)
    field_simp
    linarith only [al]
  have first := (physical_subcritical_potential hm hms hs).1
  have ge := integral_mono_ae (mass.1.const_mul s) first (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun x hx => mul_le_mul_of_nonneg_right hx.le (kernel_pos hm hms hx)))
  rw [integral_const_mul] at ge
  have hn : slitPotential s m ≤ -s := by
    unfold slitPotential; linarith only [ge,mul_le_mul_of_nonneg_left half hs0.le]
  have hsin : sinh (π*s/2)≤1 := by
    rw [←critical_slit_value.2]; apply sinh_le_sinh.2; gcongr
  have hlog := Real.log_nonpos (sinh_nonneg_iff.2 (by positivity)) hsin
  have hP := (physical_subcritical_potential hm hms hs).2
  have base : slitPotential s m+2*m≤0 := hP.trans (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by positivity) hb.le) hlog)
  linarith only [base,hn,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) (hn.trans (neg_nonpos.mpr hs0.le))]

end ModularTwelve
