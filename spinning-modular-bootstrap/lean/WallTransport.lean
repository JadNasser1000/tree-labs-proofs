import SlitKernel

namespace ModularTwelve
open Real MeasureTheory Set

/-- Real coordinate of the folded upper half-plane on the slit.
The two reflected sides have opposite coordinates. -/
noncomputable def boundaryCoord (v x : ℝ) := √((cosh (π*x)-v)/(cosh (π*x)+1))
noncomputable def cauchy (b y : ℝ) := 2*b/(π*(b^2+y^2))
noncomputable def wallJacob (v x : ℝ) :=
  (sinh (π*x)*π*(v+1)/(cosh (π*x)+1)^2)/(2*boundaryCoord v x)

private theorem increasing {s x : ℝ} (hs : 0 ≤ s) (hx : s<x) :
    cosh (π*s) < cosh (π*x) := by
  rw [cosh_lt_cosh, abs_of_nonneg (mul_nonneg pi_pos.le hs),
    abs_of_nonneg (mul_nonneg pi_pos.le (hs.trans hx.le))]
  exact mul_lt_mul_of_pos_left hx pi_pos

theorem boundary_deriv {v x : ℝ} (hv : v < cosh (π*x)) :
    HasDerivAt (boundaryCoord v) (wallJacob v x) x := by
  let u := cosh (π*x)
  have hden : u+1 ≠ 0 := (by dsimp [u]; positivity : 0 < u+1).ne'
  have hcos : HasDerivAt (fun z : ℝ => cosh (π*z)) (sinh (π*x)*π) x := by
    simpa [Function.comp_def] using (((hasDerivAt_id x).const_mul π).cosh)
  have harg := (hcos.sub_const v).div (hcos.add_const 1) hden
  have hn : (u-v)/(u+1) ≠ 0 := (div_pos (sub_pos.mpr hv) (by dsimp [u]; positivity)).ne'
  have hh := harg.sqrt hn
  change HasDerivAt (boundaryCoord v) _ x at hh
  convert hh using 1
  unfold wallJacob boundaryCoord
  simp only [Pi.div_apply]
  ring

theorem physical_pullback {m s x : ℝ} (hm : 0 ≤ m) (hms : m<s) (hsx : s<x) :
    let c := cosh (π*m)
    let v := cosh (π*s)
    let b := √((v-c)/(c+1))
    cauchy b (boundaryCoord v x) * wallJacob v x = slitKernel m s x := by
  dsimp only
  let c := cosh (π*m)
  let v := cosh (π*s)
  let u := cosh (π*x)
  have hc : 1 ≤ c := one_le_cosh _
  have hcv : c < v := increasing hm hms
  have hvu : v < u := increasing (hm.trans hms.le) hsx
  have huc := sub_pos.mpr (hcv.trans hvu)
  have hV := sub_pos.mpr hcv
  have hU := sub_pos.mpr hvu
  have hC : 0 < c+1 := by linarith
  have hU1 : 0 < u+1 := by linarith
  have hU0 : 0 ≤ u-1 := by linarith
  have hV1 : 0 < v+1 := by linarith
  have hZ : (v-c)/(c+1)+(u-v)/(u+1)=(u-c)*(v+1)/((c+1)*(u+1)) := by field_simp; ring
  have hsinh : sinh (π*x) = √(u-1)*√(u+1) := by
    apply (sq_eq_sq₀ (sinh_nonneg_iff.2 (mul_nonneg pi_pos.le (hm.trans (hms.trans hsx).le)))
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).1
    rw [mul_pow, sq_sqrt hU0, sq_sqrt hU1.le]
    dsimp [u]; nlinarith [cosh_sq_sub_sinh_sq (π*x)]
  change 2*√((v-c)/(c+1))/(π*((√((v-c)/(c+1)))^2+(√((u-v)/(u+1)))^2)) *
    ((sinh (π*x)*π*(v+1)/(u+1)^2)/(2*√((u-v)/(u+1)))) =
      √((v-c)*(c+1)*(u-1))/((u-c)*√(u-v))
  rw [sq_sqrt (div_pos hV hC).le, sq_sqrt (div_pos hU hU1).le, hZ, hsinh,
    sqrt_div hV.le, sqrt_div hU.le, sqrt_mul (mul_nonneg hV.le hC.le), sqrt_mul hV.le]
  have hrC := sqrt_pos.2 hC
  have hrU := sqrt_pos.2 hU
  have hrU1 := sqrt_pos.2 hU1
  field_simp
  ring_nf
  rw [sq_sqrt (by linarith : 0 ≤ 1+u), sq_sqrt (by linarith : 0 ≤ 1+c)]
  ring

/-- The pushforward identity includes the slit tip by one-sided substitution.
Test functions may have arbitrary compact support inside a finite wall interval. -/
theorem right_wall_transport {m s R : ℝ} (hm : 0≤m) (hms : m<s) (hsR : s<R)
    (f : ℝ → ℝ) :
    let c := cosh (π*m)
    let v := cosh (π*s)
    let b := √((v-c)/(c+1))
    (∫ x in s..R, f (boundaryCoord v x)*slitKernel m s x) =
    ∫ y in 0..boundaryCoord v R, f y * cauchy b y := by
  let c := cosh (π*m)
  let v := cosh (π*s)
  let b := √((v-c)/(c+1))
  have hs := hm.trans hms.le
  have hc : Continuous (boundaryCoord v) := by
    unfold boundaryCoord
    apply Real.continuous_sqrt.comp
    have hnum : Continuous (fun x : ℝ => cosh (π*x)-v) := by fun_prop
    have hden : Continuous (fun x : ℝ => cosh (π*x)+1) := by fun_prop
    exact hnum.div hden (fun x => (by positivity : 0 < cosh (π*x)+1).ne')
  have key := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:=s) (b:=R) (f:=boundaryCoord v) (f':=wallJacob v) (g:=fun y => f y*cauchy b y)
    hc.continuousOn (fun x hx => boundary_deriv (increasing hs (by simpa [min_eq_left hsR.le] using hx.1)))
    (fun x hx => by
      have hxo : s<x := by simpa [min_eq_left hsR.le] using hx.1
      have h1 := sinh_nonneg_iff.2 (mul_nonneg pi_pos.le (hs.trans hxo.le))
      unfold wallJacob boundaryCoord
      dsimp [v]
      positivity)
  have hzero : boundaryCoord v s=0 := by simp [boundaryCoord,v]
  rw [hzero] at key
  refine Eq.trans ?_ key
  apply intervalIntegral.integral_congr_Ioo_of_le hsR.le
  intro x hx
  change f (boundaryCoord v x) * slitKernel m s x = (f (boundaryCoord v x)*cauchy b (boundaryCoord v x))*wallJacob v x
  rw [mul_assoc, show cauchy b (boundaryCoord v x)*wallJacob v x = slitKernel m s x from physical_pullback hm hms hx.1]

end ModularTwelve
