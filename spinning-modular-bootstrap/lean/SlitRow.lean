import SlitKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace ModularTwelve
open Real Set MeasureTheory Filter Topology

private theorem ordered {l h : ℝ} (hl : 0 ≤ l) (hh : l<h) :
    cosh (π*l) < cosh (π*h) := by
  rw [cosh_lt_cosh, abs_of_nonneg (mul_nonneg pi_pos.le hl),
    abs_of_nonneg (mul_nonneg pi_pos.le (hl.trans hh.le))]
  exact mul_lt_mul_of_pos_left hh pi_pos

noncomputable def rowPrimitive (c v x : ℝ) :=
  2/π * arctan (√((cosh (π*x)-v)/(v-c)))
noncomputable def rowMajorant (c v x : ℝ) :=
  sinh (π*x)*√(v-c) / ((cosh (π*x)-c)*√(cosh (π*x)-v))

theorem row_deriv {c v x : ℝ} (hcv : c<v) (hv : v<cosh (π*x)) :
    HasDerivAt (rowPrimitive c v) (rowMajorant c v x) x := by
  let u := cosh (π*x)
  have hp := sub_pos.mpr hcv
  have hq : 0 < u-v := sub_pos.mpr hv
  have huc : 0 < u-c := by linarith
  have hs := (Real.hasDerivAt_cosh (π*x)).comp x ((hasDerivAt_id x).const_mul π)
  have hd : HasDerivAt (fun z : ℝ => (cosh (π*z)-v)/(v-c)) (sinh (π*x)*π/(v-c)) x := by
    simpa [Function.comp_def] using ((hs.sub_const v).div_const (v-c))
  have hsqrt := hd.sqrt (div_pos hq hp).ne'
  have hh := (hsqrt.arctan).const_mul (2/π)
  change HasDerivAt (rowPrimitive c v) _ x at hh
  convert hh using 1
  unfold rowMajorant
  change sinh (π*x)*√(v-c)/((u-c)*√(u-v)) = _
  dsimp [u] at *
  rw [Real.sq_sqrt (div_pos hq hp).le, Real.sqrt_div hq.le]
  have h1 := Real.sqrt_pos.mpr hp
  have h2 := Real.sqrt_pos.mpr hq
  have h3 : 1 + (u-v)/(v-c) = (u-c)/(v-c) := by field_simp; ring
  dsimp [u] at h3
  rw [h3]
  field_simp

theorem row_dom {m s x : ℝ} (hm : 0≤m) (hms : m<s) (hsx : s<x) :
    slitKernel m s x ≤ rowMajorant (cosh (π*m)) (cosh (π*s)) x := by
  let c := cosh (π*m)
  let v := cosh (π*s)
  let u := cosh (π*x)
  have hcv : c<v := ordered hm hms
  have hvu : v<u := ordered (hm.trans hms.le) hsx
  have h1 : 1 ≤ c := one_le_cosh _
  have h2 : 0 ≤ sinh (π*x) := sinh_nonneg_iff.mpr (mul_nonneg pi_pos.le (hm.trans (hms.trans hsx).le))
  have hs : sinh (π*x)^2=(u+1)*(u-1) := by dsimp [u]; nlinarith [cosh_sq_sub_sinh_sq (π*x)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (sub_nonneg.mpr (hcv.trans hvu).le) (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg h2 (Real.sqrt_nonneg _))
  change √((v-c)*(c+1)*(u-1))^2 ≤ (sinh (π*x)*√(v-c))^2
  have hvc := sub_pos.mpr hcv
  have hc1 : 0 ≤ c+1 := by linarith
  have hu1 : 0 ≤ u-1 := by linarith
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hvc.le, hs]
  nlinarith only [mul_nonneg (mul_nonneg hvc.le hu1) (sub_nonneg.mpr (hcv.trans hvu).le)]

theorem row_majorant_mass {m s : ℝ} (hm : 0≤m) (hms : m<s) :
    IntegrableOn (rowMajorant (cosh (π*m)) (cosh (π*s))) (Ioi s) ∧
    (∫ x in Ioi s, rowMajorant (cosh (π*m)) (cosh (π*s)) x) = 1 := by
  let c := cosh (π*m)
  let v := cosh (π*s)
  have hcv : c < v := ordered hm hms
  have hs := hm.trans hms.le
  have lim : Tendsto (fun x : ℝ => (cosh (π*x)-v)/(v-c)) atTop atTop := by
    apply Tendsto.atTop_div_const (sub_pos.mpr hcv)
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop ((2*(N+v))/π)] with x hx
    have h := (div_le_iff₀ pi_pos).1 hx
    rw [cosh_eq]
    nlinarith [Real.add_one_le_exp (π*x), Real.exp_pos (-(π*x))]
  have hlim := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (Real.tendsto_sqrt_atTop.comp lim)
  have hprim : Tendsto (rowPrimitive c v) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=2/π)).mul hlim
    rw [show (2/π)*(π/2)=1 by field_simp] at hh
    exact hh
  have hcont : Continuous (rowPrimitive c v) := by unfold rowPrimitive; fun_prop
  have hd (x : ℝ) (hx : x ∈ Ioi s) := row_deriv hcv (ordered hs hx)
  have hn (x : ℝ) (hx : x ∈ Ioi s) : 0 ≤ rowMajorant c v x := by
    unfold rowMajorant
    have hxc := (hcv.trans (ordered hs hx))
    exact div_nonneg (mul_nonneg (sinh_nonneg_iff.mpr (mul_nonneg pi_pos.le (hs.trans hx.le)))
      (Real.sqrt_nonneg _)) (mul_nonneg (sub_nonneg.mpr hxc.le) (Real.sqrt_nonneg _))
  have hc := hcont.continuousAt.continuousWithinAt (x:=s) (s:=Ici s)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn hprim, ?_⟩
  have hh := integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn hprim
  simpa [rowPrimitive, v] using hh

end ModularTwelve
