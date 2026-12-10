import Tip
import WallTransport

namespace ModularTwelve
open Real Set Filter MeasureTheory
open scoped Topology

private theorem ordered {m s : ℝ} (hm : 0≤m) (hms : m<s) :
    cosh (π*m)<cosh (π*s) :=
  Real.cosh_strictMonoOn (mul_nonneg pi_pos.le hm) (mul_nonneg pi_pos.le (hm.trans hms.le))
    (mul_lt_mul_of_pos_left hms pi_pos)

private theorem double_cosh (z : ℝ) : cosh (π*z)+1=2*cosh (π*z/2)^2 := by
  have h := Real.cosh_two_mul (π*z/2)
  rw [show 2*(π*z/2)=π*z by ring] at h
  linarith [Real.cosh_sq_sub_sinh_sq (π*z/2)]

/-- The same real potential coordinate recovers physical position on the slit and at its center. -/
theorem hyperbolic_potential_coordinate (s x : ℝ) (hx : 0≤x) :
    let q := cosh (π*s/2)
    let a := sinh (π*s/2)
    let t := (cosh (π*x)-cosh (π*s))/(cosh (π*x)+1)
    log (q+√(a^2+t))-log (1-t)/2=π*x/2 := by
  let q := cosh (π*s/2)
  let a := sinh (π*s/2)
  let p := cosh (π*x/2)
  let r := sinh (π*x/2)
  let t := (cosh (π*x)-cosh (π*s))/(cosh (π*x)+1)
  have hp : 0<p := Real.cosh_pos _
  have hq : 0<q := Real.cosh_pos _
  have hr : 0≤r := Real.sinh_nonneg_iff.2 (by positivity)
  have hs : q^2-a^2=1 := Real.cosh_sq_sub_sinh_sq _
  have hpr : p^2-r^2=1 := Real.cosh_sq_sub_sinh_sq _
  have dx : cosh (π*x)+1=2*p^2 := double_cosh _
  have ds : cosh (π*s)+1=2*q^2 := double_cosh _
  have dx0 : 0<cosh (π*x)+1 := by positivity
  have ht : 1-t=(q/p)^2 := by
    dsimp only [t]; rw [div_pow]
    field_simp
    linear_combination (norm := ring_nf) p^2*ds - q^2*dx
  have hg : a^2+t=(q*r/p)^2 := by
    rw [show t=1-(q/p)^2 by linarith only [ht], div_pow,div_pow]
    field_simp
    linear_combination (norm := ring_nf) -p^2*hs + q^2*hpr
  change log (q+√(a^2+t))-log (1-t)/2=_
  rw [hg,Real.sqrt_sq (by positivity),ht,Real.log_pow]
  have hpR : 0<p+r := by linarith
  have prod : q+q*r/p=(q/p)*(p+r) := by field_simp
  rw [prod,Real.log_mul (div_pos hq hp).ne' hpR.ne']
  have he : log (p+r)=π*x/2 := by rw [show p+r=exp (π*x/2) from Real.cosh_add_sinh _, Real.log_exp]
  linarith

theorem boundary_coord_tendsto (v : ℝ) : Tendsto (boundaryCoord v) atTop (𝓝 1) := by
  have hd : Tendsto (fun x : ℝ => cosh (π*x)+1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop (2*N/π)] with x hx
    have h := (div_le_iff₀ pi_pos).1 hx
    rw [cosh_eq]
    nlinarith [Real.add_one_le_exp (π*x), Real.exp_pos (-(π*x))]
  have h : Tendsto (fun x : ℝ => 1-(v+1)*(cosh (π*x)+1)⁻¹) atTop (𝓝 (1-(v+1)*0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hd))
  simp only [mul_zero,sub_zero] at h
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simp only [Real.sqrt_one] at hs
  apply hs.congr
  intro x
  change √(1-(v+1)*(cosh (π*x)+1)⁻¹) = _
  unfold boundaryCoord
  congr 1
  have hn : 0<cosh (π*x)+1 := by positivity
  field_simp
  ring

/-- Equality of the actual improper first moment and the compact Cauchy integral,
with absolute integrability on the whole physical half-line. -/
theorem physical_first_moment {m s : ℝ} (hm : 0≤m) (hms : m<s) :
    let a := sinh (π*s/2)
    let q := cosh (π*s/2)
    let v := cosh (π*s)
    let c := cosh (π*m)
    let b := √((v-c)/(c+1))
    IntegrableOn (fun x => x*slitKernel m s x) (Ioi s) ∧
      (π/2)*(∫ x in Ioi s,x*slitKernel m s x) =
        (2*b/π)*(∫ y in (0:ℝ)..1,Utip a q y/(b^2+y^2)) := by
  let a := sinh (π*s/2)
  let q := cosh (π*s/2)
  let v := cosh (π*s)
  let c := cosh (π*m)
  let b := √((v-c)/(c+1))
  let W := fun y => Utip a q y*cauchy b y
  let M := fun x => x*slitKernel m s x
  have hs := hm.trans hms.le
  have hq : 0<q := cosh_pos _
  have hc : 0<c := cosh_pos _
  have hv : c<v := ordered hm hms
  have hb : 0<b := sqrt_pos.2 (div_pos (sub_pos.mpr hv) (by linarith))
  have loc (l r : ℝ) : IntervalIntegrable W volume l r := by
    have hcau : Continuous (cauchy b) := by
      unfold cauchy; fun_prop (disch := first | positivity | intro y; positivity)
    have h1 : Continuous (fun y : ℝ => log (q+√(a^2+y^2))) := by
      fun_prop (disch := first | positivity | intro y; positivity)
    have h2 : IntervalIntegrable (fun y : ℝ => log (1-y^2)) volume l r :=
      (analyticOnNhd_const.sub (analyticOnNhd_id.pow 2)).meromorphicOn.intervalIntegrable_log
    exact ((h1.intervalIntegrable l r).sub (h2.div_const 2)).mul_continuousOn hcau.continuousOn
  have cont := intervalIntegral.continuous_primitive loc 0
  have conv := (cont.continuousAt (x:=1)).tendsto.comp (boundary_coord_tendsto v)
  have pos (x : ℝ) (hx : s<x) : 0≤slitKernel m s x := by
    have ho := sub_pos.mpr (ordered hm (hms.trans hx))
    unfold slitKernel; positivity
  have finite (R : ℝ) (hR : s<R) : (π/2)*(∫ x in s..R,M x) = ∫ y in 0..boundaryCoord v R,W y := by
    have tr := right_wall_transport hm hms hR (Utip a q)
    apply Eq.trans _ tr
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hR.le
    intro x hx
    have hz := hyperbolic_potential_coordinate s x (hs.trans hx.1.le)
    have hsq : (boundaryCoord v x)^2=(cosh (π*x)-v)/(cosh (π*x)+1) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (ordered hs hx.1).le) (by positivity))
    change π/2*(x*slitKernel m s x) = Utip a q (boundaryCoord v x)*slitKernel m s x
    unfold Utip
    rw [hsq]
    change log (q+√(a^2+(cosh (π*x)-v)/(cosh (π*x)+1)))-log (1-(cosh (π*x)-v)/(cosh (π*x)+1))/2 = π*x/2 at hz
    rw [hz]
    ring
  have meas : Measurable M := by dsimp [M,slitKernel]; fun_prop
  have MI (R : ℝ) : IntegrableOn M (Ioc s R) := by
    apply (((row_majorant_mass hm hms).1.mono_set Ioc_subset_Ioi_self).const_mul (|R|)).mono' meas.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro x hx
    have hx0 := hs.trans hx.1.le
    change ‖x*slitKernel m s x‖ ≤ |R| * rowMajorant c v x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx0 (pos x hx.1))]
    exact mul_le_mul (hx.2.trans (le_abs_self R)) (row_dom hm hms hx.1) (pos x hx.1) (abs_nonneg _)
  let I := ∫ y in (0:ℝ)..1,W y
  have lim : Tendsto (fun R : ℝ => ∫ x in s..R,M x) atTop (𝓝 ((2/π)*I)) := by
    apply ((tendsto_const_nhds (x:=2/π)).mul conv).congr'
    filter_upwards [eventually_gt_atTop s] with R hR
    change (2/π)*(∫ y in 0..boundaryCoord v R,W y)=_
    rw [← finite R hR,←mul_assoc,show 2/π*(π/2)=1 by field_simp,one_mul]
  have mi : IntegrableOn M (Ioi s) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_tendsto ((2/π)*I) s MI tendsto_id
    apply lim.congr'
    filter_upwards [eventually_gt_atTop s] with R hR
    apply intervalIntegral.integral_congr_Ioo_of_le hR.le
    intro x hx
    exact (Real.norm_of_nonneg (mul_nonneg (hs.trans hx.1.le) (pos x hx.1))).symm
  refine ⟨mi,?_⟩
  have E := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi s mi tendsto_id) lim
  change π/2*(∫ x in Ioi s,M x) = _
  rw [E,←mul_assoc,show π/2*(2/π)=1 by field_simp,one_mul]
  change (∫ y in (0:ℝ)..1,W y) = 2*b/π*(∫ y in (0:ℝ)..1,Utip a q y/(b^2+y^2))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp [W,cauchy]
  rw [div_mul_eq_div_div]
  ring

end ModularTwelve
