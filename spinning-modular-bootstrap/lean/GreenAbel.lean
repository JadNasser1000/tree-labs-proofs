import EdgeHead
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace ModularTwelve
open Real MeasureTheory Set Filter
open scoped Topology

/-- Abel kernel in the dimensionless hyperbolic coordinate. -/
noncomputable def abelLoss (q t : ℝ) := log (cosh t+q)-log |cosh t-q|

private theorem factor_pos {s : ℝ} (hs : s≠0) : 0<translatedFactor s 0 := by
  simp only [translatedFactor,mul_zero,cos_zero]
  exact div_pos (sub_pos.mpr (one_lt_cosh.mpr (mul_ne_zero pi_ne_zero hs))) (by positivity)

private theorem shift_pair (b t : ℝ) (hb : 0≤b) (ht : 0<t) (ne : t≠b) :
    2*abelLoss (cosh b) t =
      -log (limitingSitePair ((t-b)/π)) + -log (limitingSitePair ((t+b)/π)) := by
  let x := t/π
  let y := b/π
  have diff : x-y≠0 := by dsimp [x,y]; rw [←sub_div]; exact div_ne_zero (sub_ne_zero.mpr ne) pi_ne_zero
  have sum : 0<x+y := add_pos_of_pos_of_nonneg (div_pos ht pi_pos) (div_nonneg hb pi_pos.le)
  have X : π*x=t := by dsimp [x]; field_simp
  have Y : π*y=b := by dsimp [y]; field_simp
  have neq : cosh t-cosh b≠0 := sub_ne_zero.mpr (fun z => ne (cosh_strictMonoOn.injOn ht.le hb z))
  have V : -log (sitePair x y 0)=2*abelLoss (cosh b) t := by
    simp only [sitePair,X,Y,mul_zero,cos_zero,sin_zero,mul_one,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
    rw [←div_pow,log_pow,log_div neq (add_pos (cosh_pos _) (cosh_pos _)).ne']
    unfold abelLoss; rw [Real.log_abs]; push_cast; ring
  rw [←V,site_pair_factorization,log_mul (factor_pos diff).ne' (factor_pos sum.ne').ne',neg_add]
  rw [translated_zero_profile diff,translated_zero_profile sum.ne',
    profile_log_pair (abs_pos.mpr diff),profile_log_pair (abs_pos.mpr sum.ne')]
  simp only [limitingSitePair,abs_abs]
  rw [show (t-b)/π=x-y by dsimp [x,y]; ring,show (t+b)/π=x+y by dsimp [x,y]; ring]

/-- Saturation of the Abel kernel, including its logarithmic singularity. -/
theorem abel_saturated {q : ℝ} (hq : 1≤q) :
    (∫ t in Ioi (0:ℝ),abelLoss q t)=π^2/2 := by
  let b := arcosh q
  let G := fun z => -log (limitingSitePair z)
  let F := fun t : ℝ => G (t/π)
  have B : 0≤b := arcosh_nonneg hq
  have Q : cosh b=q := cosh_arcosh hq
  have gmass : (∫ z : ℝ,G z)=π := limiting_pair_log_mass
  have gi : Integrable G := by by_contra h; rw [integral_undef h] at gmass; exact pi_pos.ne gmass
  have fi : Integrable F := gi.comp_div pi_ne_zero
  have M : (∫ t : ℝ,F t)=π^2 := by
    rw [show (∫ t : ℝ,F t)= |π| *(∫ z : ℝ,G z) from Measure.integral_comp_div G π,
      abs_of_pos pi_pos,gmass,sq]
  have even (u : ℝ) : F (-u)=F u := by dsimp [F,G,limitingSitePair]; rw [neg_div,abs_neg]
  let left := fun t : ℝ => F (t-b)
  have li : Integrable left := by simpa [left,sub_eq_add_neg] using fi.comp_add_right (-b)
  have Z := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi li
  rw [compl_Ioi,←neg_zero,←integral_comp_neg_Ioi,neg_zero] at Z
  have ev (t : ℝ) : left (-t)=F (t+b) := by dsimp only [left]; rw [show -t-b= -(t+b) by ring,even]
  simp_rw [ev] at Z
  have lm : (∫ t : ℝ,left t)=π^2 := by simpa only [left,sub_eq_add_neg,integral_add_right_eq_self] using M
  rw [lm] at Z
  have eq : (∫ t in Ioi (0:ℝ),2*abelLoss q t)=∫ t in Ioi (0:ℝ),left t+F (t+b) := by
    apply integral_congr_ae
    change ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),2*abelLoss q t=left t+F (t+b)
    rw [ae_restrict_iff' measurableSet_Ioi]
    have atom : ∀ᵐ t : ℝ ∂volume, t∉({b}:Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [atom] with t ne
    intro ht; rw [←Q]; exact shift_pair b t B ht ne
  rw [integral_const_mul,integral_add li.integrableOn (fi.comp_add_right b).integrableOn] at eq
  linarith only [Z,eq]

private theorem derivative_integral {r : ℝ} (hr : 0≤r) (ro : r<1) :
    (∫ t in Ioi (0:ℝ), (2*cosh t)/(cosh t^2-r^2))=π/√(1-r^2) := by
  let a := √(1-r^2)
  have ar : 0<1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr ro) (show 0<1+r by linarith)]
  have ap : 0<a := sqrt_pos.mpr ar
  have aa : a^2=1-r^2 := sq_sqrt ar.le
  have im : sinh '' Ioi (0:ℝ)=Ioi 0 := by
    ext u; constructor
    · rintro ⟨s,hs,rfl⟩; exact sinh_pos_iff.mpr hs
    · intro h; exact ⟨arsinh u,arsinh_pos_iff.mpr h,sinh_arsinh u⟩
  let f := fun w : ℝ => 2/(a^2+w^2)
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (_ : t∈Ioi (0:ℝ)) => (hasDerivAt_sinh t).hasDerivWithinAt) sinh_injective.injOn f
  rw [im] at H
  have g (t : ℝ) : |cosh t| • f (sinh t)=2*cosh t/(cosh t^2-r^2) := by
    rw [abs_of_pos (cosh_pos _),smul_eq_mul]; unfold f; rw [aa,show 1-r^2+sinh t^2=cosh t^2-r^2 by linarith only [cosh_sq_sub_sinh_sq t]]
    ring
  simp_rw [g] at H
  rw [←H]
  have e (w : ℝ) : f w=(2/a^2)*(1+(w*a⁻¹)^2)⁻¹ := by
    unfold f; field_simp
  simp_rw [e]
  rw [integral_const_mul,integral_comp_mul_right_Ioi (fun z : ℝ => (1+z^2)⁻¹) _ (inv_pos.mpr ap),
    zero_mul,inv_inv,smul_eq_mul,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero]
  change 2/a^2*(a*(π/2))=π/a
  field_simp

private theorem primitive_kernel {q t : ℝ} (hq : 0<q) (qo : q<1) :
    (∫ r in Ioc (0:ℝ) q, 2*cosh t/(cosh t^2-r^2))=abelLoss q t := by
  let A := cosh t
  have ap : 0<A := cosh_pos _
  have aq : q<A := qo.trans_le (one_le_cosh _)
  have D {r : ℝ} (hr : r∈Icc 0 q) : HasDerivAt (fun r : ℝ => log (A+r)-log (A-r))
      (2*A/(A^2-r^2)) r := by
    have pp : 0<A+r := by linarith only [hr.1,ap]
    have pm : 0<A-r := by linarith only [hr.2,aq]
    convert (((hasDerivAt_id r).const_add A).log pp.ne').sub (((hasDerivAt_id r).const_sub A).log pm.ne') using 1
    · rfl
    · have fac : A^2-r^2=(A+r)*(A-r) := by ring
      simp only [id_eq]; rw [fac]; field_simp; ring
  have ci : ContinuousOn (fun r => 2*A/(A^2-r^2)) (Icc 0 q) := by
    apply continuousOn_const.div (g:=fun r : ℝ => A^2-r^2) (by fun_prop)
    intro r hr
    have h₁ : 0<A-r := by linarith only [aq,hr.2]
    have h₂ : 0<A+r := by linarith only [ap,hr.1]
    exact (show 0<A^2-r^2 by nlinarith only [mul_pos h₁ h₂]).ne'
  rw [←intervalIntegral.integral_of_le hq.le]
  have V := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=q)
    (fun r hr => D (by simpa [uIcc_of_le hq.le] using hr)) (ci.intervalIntegrable_of_Icc hq.le)
  simpa [abelLoss,A,abs_of_pos (sub_pos.mpr aq)] using V

/-- Inside the cut the same Abel kernel has the arcsine law. -/
theorem abel_unsaturated {q : ℝ} (qp : 0<q) (qo : q<1) :
    (∫ t in Ioi (0:ℝ), abelLoss q t)=π*arcsin q := by
  let f := fun (r t : ℝ) => 2*cosh t/(cosh t^2-r^2)
  let g := fun r : ℝ => π/√(1-r^2)
  have ar {r : ℝ} (hr : r∈Icc 0 q) : 0<1-r^2 := by
    nlinarith only [mul_pos (show 0<1-r by linarith only [hr.2,qo]) (show 0<1+r by linarith only [hr.1])]
  have gc : ContinuousOn g (Icc 0 q) :=
    continuousOn_const.div (continuous_sqrt.continuousOn.comp (by fun_prop) (mapsTo_univ _ _))
      (fun _ hr => (sqrt_pos.mpr (ar hr)).ne')
  have gi : IntegrableOn g (Ioc 0 q) := (intervalIntegrable_iff_integrableOn_Ioc_of_le qp.le).mp (gc.intervalIntegrable_of_Icc qp.le)
  have ri := ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) q) measurableSet_Ioc
  have pos {r : ℝ} (hr : r∈Ioc 0 q) (t : ℝ) : 0≤f r t := by
    apply div_nonneg (by positivity)
    have W := one_le_cosh t
    nlinarith only [ar (Ioc_subset_Icc_self hr),mul_nonneg (sub_nonneg.mpr W) (show 0≤cosh t+1 by positivity)]
  have joint : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 q)).prod (volume.restrict (Ioi 0))) := by
    have meas : Measurable (Function.uncurry f) := by dsimp [Function.uncurry,f]; fun_prop
    apply (integrable_prod_iff meas.aestronglyMeasurable).2
    constructor
    · filter_upwards [ri] with r hr
      by_contra h
      have I := derivative_integral hr.1.le (hr.2.trans_lt qo)
      change (∫ t in Ioi (0:ℝ), f r t)=_ at I
      change ¬IntegrableOn (f r) (Ioi 0) at h
      rw [integral_undef h] at I
      exact (div_pos pi_pos (sqrt_pos.mpr (ar (Ioc_subset_Icc_self hr)))).ne I
    · apply gi.congr
      filter_upwards [ri] with r hr
      simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (pos hr _)]
      exact (derivative_integral hr.1.le (hr.2.trans_lt qo)).symm
  have swap := integral_integral_swap joint
  have A (t : ℝ) : (∫ r in Ioc (0:ℝ) q,f r t)=abelLoss q t := primitive_kernel qp qo
  simp_rw [A] at swap
  have I := setIntegral_congr_fun (μ:=volume) (s:=Ioc 0 q) measurableSet_Ioc
    (f:=fun r => ∫ t in Ioi (0:ℝ),f r t) (g:=g)
    (fun r hr => derivative_integral hr.1.le (hr.2.trans_lt qo))
  rw [I] at swap
  rw [←swap,←intervalIntegral.integral_of_le qp.le]
  have D (r : ℝ) (hr : r∈uIcc 0 q) : HasDerivAt (fun r => π*arcsin r) (g r) r := by
    rw [uIcc_of_le qp.le] at hr
    simpa [g,div_eq_mul_inv] using (hasDerivAt_arcsin (by linarith only [hr.1]) (by linarith only [qo,hr.2])).const_mul π
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D (gc.intervalIntegrable_of_Icc qp.le)]
  simp

end ModularTwelve
