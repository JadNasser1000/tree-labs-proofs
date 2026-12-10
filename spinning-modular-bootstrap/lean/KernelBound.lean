import KernelAnalytic
import DiskBarrier

namespace ModularTwelve
open Real MeasureTheory Set

private theorem sinh_short {R a : ℝ} (ha : 0<a) (hle : a≤R) (hR : R≤2*a) (hd : R-a≤1) :
    sinh R ≤ 6*sinh a := by
  have hR0 := ha.trans_le hle
  have ratio (t : ℝ) (ht : 0<t) : (∫ v in (0:ℝ)..1,cosh (v*t))=sinh t/t := by
    have der (v : ℝ) : HasDerivAt (fun z : ℝ => sinh (z*t)/t) (cosh (v*t)) v := by
      apply ((((hasDerivAt_id v).mul_const t).sinh).div_const t).congr_deriv
      simp [ht.ne']
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => der v)
      ((show Continuous (fun v : ℝ => cosh (v*t)) by fun_prop).intervalIntegrable 0 1)
  have step (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : cosh (v*R) ≤ 3*cosh (v*a) := by
    have h : v*R-v*a ≤ 1 := by
      rw [←mul_sub]
      exact (mul_le_mul hv.2 hd (sub_nonneg.mpr hle) zero_le_one).trans_eq (one_mul _)
    have e3 : exp 1≤3 := by
      have K := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=1) (by norm_num))).2
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right ((exp_le_exp.2 h).trans e3) (cosh_pos _).le)
    simp only [Real.cosh_eq]
    rw [mul_div_assoc',mul_add,←exp_add,←exp_add,sub_add_cancel]
    have H := mul_nonneg hv.1 (sub_nonneg.mpr hle)
    linarith only [Real.exp_le_exp.2 (show -(v*R)≤v*R-v*a + -(v*a) by linarith only [H])]
  have K := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    ((show Continuous (fun v : ℝ => cosh (v*R)) by fun_prop).intervalIntegrable 0 1)
    ((show Continuous (fun v : ℝ => 3*cosh (v*a)) by fun_prop).intervalIntegrable 0 1) step
  rw [intervalIntegral.integral_const_mul,ratio _ ha,ratio _ hR0,mul_div_assoc',div_le_div_iff₀ hR0 ha] at K
  have H := mul_le_mul_of_nonneg_left hR (show 0≤sinh a from sinh_nonneg_iff.2 ha.le)
  apply le_of_mul_le_mul_right (a:=a) _ ha
  linarith only [K,H]

private theorem separated_cosh {r R : ℝ} (hr : 4≤r) (hd : 1/2≤R-r) : cosh r ≤ (3/4)*cosh R := by
  have e1 : (3/2:ℝ)≤exp (R-r) := by linarith only [hd,Real.add_one_le_exp (R-r)]
  have e2 : (8:ℝ)≤exp (2*r) := by linarith only [hr,Real.add_one_le_exp (2*r)]
  have h1 := mul_le_mul_of_nonneg_right e1 (exp_pos r).le
  have h2 := mul_le_mul_of_nonneg_right e2 (exp_pos (-r)).le
  rw [←exp_add,sub_add_cancel] at h1
  rw [←exp_add,show 2*r+-r=r by ring] at h2
  simp only [cosh_eq]
  linarith only [h1,h2,exp_pos (-R)]

/-- Uniform bound for the actual shifted cosine kernel on the full unit strip. -/
theorem factored_cosine_bound {α t : ℝ} (hα : 100≤α) (ht : 0≤t) {z : ℂ} (hz : |z.im|≤1) :
    ‖factoredCos α t z‖ ≤ 8*vacuumChiral α t := by
  let A := 4*π*α
  let R := A*t
  let v := √(1-1/α)
  let r := R*v
  let a := (R+r)/2
  have ha0 : 0<α := by linarith
  have hA : 0<A := by dsimp [A]; positivity
  have hR : 0≤R := mul_nonneg hA.le ht
  have hv0 : 0≤v := sqrt_nonneg _
  have hv1 : v≤1 := Real.sqrt_le_one.2 (by linarith [one_div_pos.mpr ha0])
  have hvhalf : 1/2≤v := by
    apply Real.le_sqrt_of_sq_le
    have h := (div_le_iff₀ ha0).2 (show 1≤(1/2)*α by linarith)
    linarith
  have hr0 : 0≤r := mul_nonneg hR hv0
  have hrR : r≤R := mul_le_of_le_one_right hR hv1
  have hv2 : v^2=1-1/α := Real.sq_sqrt (sub_nonneg.mpr ((div_le_one ha0).2 (by linarith)))
  have gap : (R-r)*(1+v)=R/α := by
    dsimp [r]
    linear_combination (norm := ring_nf) -R*hv2
  have lower : R/(2*α)≤R-r := by
    have G := mul_le_mul_of_nonneg_left (show 1+v≤2 by linarith) (sub_nonneg.mpr hrR)
    rw [gap] at G
    linarith only [G,show R/(2*α)=R/α/2 by ring]
  have upper : R-r≤R/α := by
    rw [←gap]
    exact le_mul_of_one_le_right (sub_nonneg.mpr hrR) (by linarith)
  have val : vacuumChiral α t=cosh R-cosh r := by
    change cosh R-cosh ((A-A*(1-v))*t)=_
    rw [show (A-A*(1-v))*t=r by dsimp [r,R]; ring]
  have W0 := physical_chiral_nonneg (show 2≤α by linarith) t
  by_cases small : R≤α
  · have B := factoredCos_step hR (one_div_pos.mpr ha0).le hz
    change ‖factoredCos α t z‖ ≤ R*sinh R/2*(1/α) at B
    by_cases zero : R=0
    · rw [zero] at B
      apply B.trans
      simpa using (show 0≤8*vacuumChiral α t by positivity)
    have Rpos : 0<R := lt_of_le_of_ne hR (Ne.symm zero)
    have ap : 0<a := by dsimp [a]; positivity
    have hal : a≤R := by dsimp [a]; linarith
    have hRa : R≤2*a := by dsimp [a]; linarith
    have diff : R-a≤1 := by
      have := (div_le_one ha0).2 small
      dsimp [a]; linarith only [this,upper,hrR]
    have sh := sinh_short ap hal hRa diff
    have prod : vacuumChiral α t=2*sinh a*sinh ((R-r)/2) := by
      let b := (R-r)/2
      have e1 : cosh R=cosh (a+b) := congrArg cosh (by dsimp [a,b]; ring)
      have e2 : cosh r=cosh (a-b) := congrArg cosh (by dsimp [a,b]; ring)
      rw [val,e1,e2,cosh_add,cosh_sub]
      dsimp only [b]; ring
    have hch := Real.self_le_sinh_iff.2 (show 0≤(R-r)/2 by linarith)
    have H : R/(2*α)*sinh a ≤ vacuumChiral α t := by
      rw [prod]
      nlinarith only [mul_le_mul_of_nonneg_right lower (sinh_nonneg_iff.2 ap.le),
        mul_le_mul_of_nonneg_left hch (sinh_nonneg_iff.2 ap.le)]
    have K := mul_le_mul_of_nonneg_left sh (show 0≤R/(2*α) by positivity)
    apply B.trans
    linarith only [K,H,W0,show R*sinh R/2*(1/α)=(R/(2*α))*sinh R by ring]
  · have hL : α≤R := le_of_not_ge small
    have hr4 : 4≤r := by dsimp [r]; nlinarith only [mul_le_mul_of_nonneg_left hvhalf hR,hL,hα]
    have hbig : 1/2≤R-r := (show 1/2≤R/(2*α) by apply (le_div_iff₀ (by positivity)).2; linarith).trans lower
    have sep := separated_cosh hr4 hbig
    have pr (w : ℂ) (h : |w.im|≤1) : ‖Complex.cos ((R:ℂ)*w)‖≤cosh R := by
      apply (cosine_norm_bound _).trans (cosh_le_cosh.2 _)
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_nonneg hR]
      exact mul_le_of_le_one_right hR h
    have bound := norm_sub_le (Complex.cos ((R:ℂ)*z)) (rootCos R (z^2+(1/α:ℝ)))
    have L := pr z hz
    have S := pr _ ((shifted_root_strip (one_div_pos.mpr ha0).le).trans hz)
    change ‖rootCos R (z^2+(1/α:ℝ))‖ ≤ cosh R at S
    rw [val]
    exact bound.trans (by linarith only [L,S,sep])

end ModularTwelve
