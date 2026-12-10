import Subcritical
import WeightedStrip

namespace ModularTwelve
open Real Set MeasureTheory
open scoped ENNReal

/-- Averaged Jensen with a uniform lower bound for the physical first moment. -/
theorem strip_moment_barrier {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip,g (-z)=g z) (hM : ∀ z ∈ unitStrip,‖g z‖≤1)
    {A r m P N T L : ℝ} (hA : 0≤A) (hm : 0≤m) (hmr : m≤r)
    (hr1 : r<criticalSlit) (hP : 0≤P) (hN : 0≤N) (hT : 1≤T)
    (hpeak : logLoss (g m) ≤ ENNReal.ofReal P)
    (hL : 0≤L) (hmoment : ∀ s ∈ Icc (r+(criticalSlit-r)/4) (r+2*((criticalSlit-r)/4)),
      L≤(2*A)*(∫ x in Ioi s,x*slitKernel m s x))
    (hmass : (∫⁻ x in Ioi (r+(criticalSlit-r)/4),
      ENNReal.ofReal (‖g (x:ℂ)‖*exp (2*A*x))) ≤ ENNReal.ofReal N) :
    let l := (criticalSlit-r)/4
    L ≤ P+log T+N/(T*l) := by
  let l := (criticalSlit-r)/4
  let lo := r+l
  let hi := r+2*l
  let W := (Ioi lo).indicator (fun x : ℝ => exp (2*A*x))
  have hl : 0<l := div_pos (sub_pos.mpr hr1) (by norm_num)
  have hvol : volume (Icc lo hi)=ENNReal.ofReal l := by rw [Real.volume_Icc]; congr 1; dsimp [lo,hi]; ring
  have hw : Measurable W := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have wp (x : ℝ) : 0≤W x := Set.indicator_nonneg (fun t _ => (exp_pos _).le) x
  have totalMass : (∫⁻ x : ℝ, ENNReal.ofReal (‖g (x:ℂ)‖*W x)) ≤ ENNReal.ofReal N := by
    have E : (fun x : ℝ => ENNReal.ofReal (‖g (x:ℂ)‖*W x)) =
        (Ioi lo).indicator (fun x : ℝ => ENNReal.ofReal (‖g (x:ℂ)‖*exp (2*A*x))) := by
      funext x
      by_cases hx : x∈Ioi lo <;> simp [W,hx]
    rw [E,lintegral_indicator measurableSet_Ioi]
    exact hmass
  have lower (s : ℝ) (hs : s∈Icc lo hi) :
      ENNReal.ofReal L ≤ ∫⁻ x, ENNReal.ofReal (log (W x))*slitDensity m s x := by
    have hsm : m<s := by linarith only [hs.1,hmr,hl,show lo=r+l from rfl]
    have hs1 : s≤criticalSlit := by dsimp [hi,l] at hs; linarith [hs.2]
    have moment := hmoment s hs
    have mi := (physical_subcritical_potential hm hsm hs1).1
    have pos (x : ℝ) (hx : s<x) : 0≤slitKernel m s x := by
      have hh := cosh_strictMonoOn (mul_nonneg pi_pos.le hm)
        (mul_nonneg pi_pos.le (hm.trans (hsm.trans hx).le)) (mul_lt_mul_of_pos_left (hsm.trans hx) pi_pos)
      unfold slitKernel; positivity
    have E : (fun x => ENNReal.ofReal (log (W x))*slitDensity m s x) =
        (Ioi s).indicator (fun x => ENNReal.ofReal ((2*A)*(x*slitKernel m s x))) := by
      funext x
      by_cases hx : s<x
      · have hxl : x∈Ioi lo := hs.1.trans_lt hx
        have hx0 := hm.trans (hsm.trans hx).le
        simp only [slitDensity,hsm,hx,and_self,ite_true,W,Set.indicator_of_mem hxl,Real.log_exp,
          Set.indicator_of_mem (show x∈Ioi s from hx)]
        rw [←ENNReal.ofReal_mul (by positivity),mul_assoc]
      · simp [slitDensity,hx,Set.mem_Ioi]
    rw [E,lintegral_indicator measurableSet_Ioi,←ofReal_integral_eq_lintegral_ofReal (mi.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => mul_nonneg (by positivity)
        (mul_nonneg (hm.trans (hsm.trans hx).le) (pos x hx)))),integral_const_mul]
    exact ENNReal.ofReal_le_ofReal moment
  have hv : ENNReal.ofReal L*volume (Icc lo hi) ≤
      ∫⁻ s in Icc lo hi, ∫⁻ x, ENNReal.ofReal (log (W x))*slitDensity m s x := by
    rw [←Measure.restrict_apply_univ (μ:=volume) (s:=Icc lo hi),←lintegral_const]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc lower)
  have H := hv.trans (weighted_strip_average ha he hM hm lo hi W hw wp T hT)
  have B := H.trans (add_le_add (add_le_add_left (mul_le_mul_left hpeak _) _)
    (mul_le_mul_right totalMass _))
  rw [hvol] at B
  have hT0 : 0<T := by linarith
  have hlog : 0≤log T := Real.log_nonneg hT
  rw [←ENNReal.ofReal_mul hL,
    ←ENNReal.ofReal_mul hP,←ENNReal.ofReal_mul (Real.log_nonneg hT),
    ←ENNReal.ofReal_mul (show (0:ℝ)≤1/T by positivity),←ENNReal.ofReal_add (by positivity)
      (mul_nonneg (Real.log_nonneg hT) hl.le),←ENNReal.ofReal_add (by positivity) (by positivity)] at B
  have BR := (ENNReal.ofReal_le_ofReal_iff (show 0≤P*l+log T*l+1/T*N by positivity)).1 B
  change L ≤ P+log T+N/(T*l)
  rw [show P+log T+N/(T*l) = ((P+log T)*l+N/T)/l by field_simp]
  apply (le_div_iff₀ hl).2
  ring_nf at BR ⊢
  linarith only [BR]

/-- Quantitative obstruction for a normalized analytic slice. N measures its actual exponential
tail beyond the first slit and P is the additive loss in its interior peak. -/
theorem normalized_slice_barrier {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip,g (-z)=g z) (hM : ∀ z ∈ unitStrip,‖g z‖≤1)
    {A r m P N T : ℝ} (hA : 0≤A) (hm : 0≤m) (hmr : m≤r)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit) (hP : 0≤P) (hN : 0≤N) (hT : 1≤T)
    (hpeak : logLoss (g m) ≤ ENNReal.ofReal (2*A*m+P))
    (hmass : (∫⁻ x in Ioi (r+(criticalSlit-r)/4),
      ENNReal.ofReal (‖g (x:ℂ)‖*exp (2*A*x))) ≤ ENNReal.ofReal N) :
    let l := (criticalSlit-r)/4
    A*lossConstant*(2*l)*√l ≤ P+log T+N/(T*l) := by
  let l := (criticalSlit-r)/4
  have hl : 0<l := div_pos (sub_pos.mpr hr1) (by norm_num)
  let L := A*(2*m+lossConstant*(2*l)*√l)
  have hL : 0≤L := by dsimp [L]; have := loss_constant_pos; positivity
  have R := strip_moment_barrier ha he hM hA hm hmr hr1 (show 0≤2*A*m+P by positivity) hN hT hpeak hL (fun s hs => by
    have hsm : m<s := by linarith only [hs.1,hmr,hl,show l=(criticalSlit-r)/4 from rfl]
    have hsl : criticalSlit/2≤s := by linarith only [hr,hs.1,hl,show l=(criticalSlit-r)/4 from rfl]
    have hsh : 2*l ≤ criticalSlit-s := by dsimp [l]; linarith [hs.2]
    have hs1 : s≤criticalSlit := by linarith
    have hdiff : l≤s-m := by linarith only [hmr,hs.1,show l=(criticalSlit-r)/4 from rfl]
    have loss := uniform_physical_loss hm hsm hsl hs1
    have small := mul_le_mul hsh (Real.sqrt_le_sqrt hdiff) (Real.sqrt_nonneg _) (sub_nonneg.mpr hs1)
    have cor := mul_le_mul_of_nonneg_left small loss_constant_pos.le
    unfold slitPotential at loss
    dsimp only [L]
    nlinarith only [mul_le_mul_of_nonneg_left (show 2*m+lossConstant*(2*l)*√l ≤
      2*(∫ x in Ioi s,x*slitKernel m s x) by linarith only [loss,cor]) hA]) hmass
  change L≤2*A*m+P+log T+N/(T*l) at R
  change A*lossConstant*(2*l)*√l≤P+log T+N/(T*l)
  dsimp [L] at R
  linarith only [R]

end ModularTwelve
