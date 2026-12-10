import CuspPrincipalMass
import CuspBarrier

namespace ModularTwelve
open MeasureTheory Real Set
open scoped ENNReal

private theorem slit_le_one : criticalSlit≤1 := by
  have t := critical_slit_value.1
  have Z := Real.self_le_sinh_iff.mpr (show 0≤π*criticalSlit/2 by positivity)
  rw [critical_slit_value.2] at Z
  linarith only [Z,mul_le_mul_of_nonneg_right Real.two_le_pi t.le]

/-- The actual interior integral supplies the peak even when its weight vanishes at zero. -/
theorem radial_interior_peak {r a : ℝ} (hr : 0≤r) (hr1 : r≤criticalSlit)
    {g w : ℝ → ℝ} (gc : Continuous g) (wc : Continuous w)
    (wb : ∀ t∈Icc 0 r,w t≤2*exp (2*a*t)) :
    ∃ m∈Icc 0 r,(∫ t in (0:ℝ)..r,|g t| *w t*t)≤2*(|g m| *exp (2*a*m)) := by
  let F := fun t => |g t| *exp (2*a*t)
  have fc : Continuous F := gc.abs.mul (by fun_prop)
  obtain ⟨m,hm,peak⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr) fc.continuousOn
  refine ⟨m,hm,?_⟩
  have nn : 0≤F m := mul_nonneg (abs_nonneg _) (exp_pos _).le
  have ri := hr1.trans slit_le_one
  have I := intervalIntegral.integral_mono_on (μ:=volume) hr
    ((gc.abs.mul wc |>.mul continuous_id).intervalIntegrable 0 r)
    (intervalIntegrable_const (c:=2*F m)) (fun t ht => by
      change |g t| *w t*t≤_
      calc
        _ ≤ (2*F t)*t := by
          convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wb t ht) (abs_nonneg _)) ht.1 using 1
          dsimp only [F]; ring
        _ ≤ (2*F m)*t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show F t≤F m from peak ht) (by norm_num : (0:ℝ)≤2)) ht.1
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (ht.2.trans ri))
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,Pi.mul_apply,id_eq] using
    I.trans (by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) ri)

/-- Uniform normalized Jensen bound, driven by the real eigenfunction, its unnormalized
interior peak, its full Bessel mass and its physical exponential tail. -/
theorem radial_mass_barrier {a A r m J B N : ℝ} (ap : 0<a) (aP : 0≤A)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit) (hm : m∈Icc 0 r)
    (jp : 0<J) (b1 : 1≤B) (n0 : 0≤N) {g h : ℝ → ℝ} (gc : Measurable h)
    (i : IntegrableOn (besselMass a h) (Ioi 0))
    (eig : ∀ t : ℝ,0≤t → ‖radialHankel a h (t:ℂ)‖=|g t|)
    (peak : J≤2*(|g m| *exp (2*a*m))) (supb : 2*a*(∫ t in Ioi (0:ℝ),besselMass a h t)≤B*J)
    (tailI : IntegrableOn (fun t => |g t| *exp (2*A*t)) (Ioi r))
    (tail : (∫ t in Ioi r,|g t| *exp (2*A*t))≤N*J) :
    let l := (criticalSlit-r)/4
    (a=A → A*lossConstant*(2*l)*√l≤log (2*B)+log (1+N/l)+1) ∧
    (∀ q : ℝ,2≤q → a=A/q → a*r≤log (2*B)+log (1+N/l)+1) := by
  let l := (criticalSlit-r)/4
  let G := fun z => radialHankel a h z/((B*J:ℝ):ℂ)
  have hl : 0<l := div_pos (sub_pos.mpr hr1) (by norm_num)
  have rp : 0≤r := (half_pos critical_slit_value.1).le.trans hr
  have bp := zero_lt_one.trans_le b1
  have bj := mul_pos bp jp
  have hs := radial_hankel_strip ap.le gc i
  have an : AnalyticOnNhd ℂ G unitStrip := hs.1.div_const
  have ev (z : ℂ) (_hz : z∈unitStrip) : G (-z)=G z := by simp only [G,hs.2.1]
  have nm (z : ℂ) : ‖G z‖=‖radialHankel a h z‖/(B*J) := by simp only [G,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bj]
  have cap (z : ℂ) (hz : z∈unitStrip) : ‖G z‖≤1 := by
    rw [nm,div_le_one bj]; exact (hs.2.2 z hz.le).trans supb
  have gm : 0 < |g m| := by
    by_contra! bad
    nlinarith only [jp,peak,mul_nonpos_of_nonpos_of_nonneg bad (exp_pos (2*a*m)).le]
  have mn := nm (m:ℂ)
  rw [eig m hm.1] at mn
  have pos : 0<‖G m‖ := mn ▸ div_pos gm bj
  have p : logLoss (G m)≤ENNReal.ofReal (2*a*m+log (2*B)) := by
    have logP := Real.log_le_log jp peak
    rw [Real.log_mul (by norm_num) (mul_pos gm (exp_pos _)).ne',Real.log_mul gm.ne' (exp_pos _).ne',log_exp] at logP
    rw [logLoss,ite_eq_right (norm_pos_iff.mp pos),mn,Real.log_div gm.ne' bj.ne',Real.log_mul bp.ne' jp.ne',
      Real.log_mul (by norm_num : (2:ℝ)≠0) bp.ne']
    exact ENNReal.ofReal_le_ofReal (by linarith only [logP])
  have n1 : 0≤log (2*B) := log_nonneg (by linarith)
  have y := tailI.const_mul (1/(B*J))
  have f (t : ℝ) (ht : t∈Ioi r) : ‖G (t:ℂ)‖*exp (2*A*t)=(1/(B*J))*(|g t| *exp (2*A*t)) := by
    rw [nm,eig t (rp.trans ht.le)]; ring
  have hmass : (∫⁻ t in Ioi (r+l),ENNReal.ofReal (‖G (t:ℂ)‖*exp (2*A*t)))≤ENNReal.ofReal N := by
    apply (lintegral_mono_set (Ioi_subset_Ioi (show r≤r+l by linarith))).trans
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => congrArg ENNReal.ofReal (f t ht))),
      ←ofReal_integral_eq_lintegral_ofReal y (ae_restrict_of_forall_mem measurableSet_Ioi (fun t _ => by positivity)),integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    calc
      _≤(1/(B*J))*(N*J) := mul_le_mul_of_nonneg_left tail (by positivity)
      _=N/B := by field_simp
      _≤N := div_le_self n0 b1
  have T1 : 1≤1+N/l := le_add_of_nonneg_right (div_nonneg n0 hl.le)
  have small : N/((1+N/l)*l)≤1 := (div_le_one (mul_pos (zero_lt_one.trans_le T1) hl)).2
    (by rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul]; linarith)
  constructor
  · rintro rfl
    have res := normalized_slice_barrier an ev cap aP hm.1 hm.2 hr hr1 n1 n0 T1 p hmass
    change _≤log (2*B)+log (1+N/l)+N/((1+N/l)*l) at res
    exact res.trans (add_le_add (le_refl _) small)
  · intro q hq eq
    subst a
    exact arithmetic_slice_barrier an ev cap aP hq hm.1 hm.2 hr hr1 n1 n0 p hmass
end ModularTwelve
