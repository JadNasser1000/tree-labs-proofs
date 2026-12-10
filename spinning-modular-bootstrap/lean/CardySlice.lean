import SliceBarrier
import Arithmetic

namespace ModularTwelve
open Real Set MeasureTheory
open scoped ENNReal

noncomputable def cardyWeight (α δ x : ℝ) :=
  let A := 4*π*α
  let k := A*(1-√(1-1/α))
  chiral A k (x+δ)*chiral A k (x-δ)

theorem cardy_gap_parameter {α : ℝ} (hα : 2≤α) :
    let A := 4*π*α
    let k := A*(1-√(1-1/α))
    1≤k ∧ k≤A := by
  let t := √(1-1/α)
  have hα0 : 0<α := by linarith
  have hh : 0≤1-1/α := by rw [sub_nonneg,div_le_one hα0]; linarith
  have ht : t^2=1-1/α := Real.sq_sqrt hh
  have ht1 : t≤1 := Real.sqrt_le_one.2 (by linarith [one_div_pos.mpr hα0])
  have ht0 : 0≤t := Real.sqrt_nonneg _
  have e : (1-t)*(1+t)=1/α := by nlinarith only [ht]
  have h : 1/α ≤ 2*(1-t) := by nlinarith only [e,mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht1)]
  have z := mul_le_mul_of_nonneg_left h hα0.le
  rw [mul_one_div_cancel hα0.ne'] at z
  constructor
  · change 1≤4*π*α*(1-t)
    nlinarith only [z,Real.two_le_pi, mul_nonneg (sub_nonneg.mpr Real.two_le_pi)
      (mul_nonneg hα0.le (sub_nonneg.mpr ht1)),mul_nonneg hα0.le (sub_nonneg.mpr ht1)]
  · change 4*π*α*(1-t) ≤ 4*π*α
    nlinarith only [mul_nonneg (show 0≤4*π*α by positivity) ht0]

/-- The true left/right chiral product dominates the exponential weight on an enlarged slit. -/
theorem cardy_weight_exterior {α δ x l : ℝ} (hα : 2≤α) (hδ : 0≤δ)
    (hl : 0<l) (hl1 : l≤1) (hx : δ+l≤x) :
    (l^4/64)*exp (2*(4*π*α)*x) ≤ cardyWeight α δ x := by
  let A := 4*π*α
  let k := A*(1-√(1-1/α))
  obtain ⟨hk1,hkA⟩ := cardy_gap_parameter hα
  have hk : 1≤k := hk1
  have pos (t : ℝ) (ht : l≤t) : l^2/8*exp (A*t) ≤ chiral A k t := by
    have ht0 := hl.le.trans ht
    have hkt : l≤k*t := ht.trans (le_mul_of_one_le_left ht0 hk)
    have h1 := chiral_lower hkA ht0 hl.le hkt
    have e := Real.add_one_le_exp l
    have h2 : exp (-l) ≤ 1/(1+l) := by
      rw [Real.exp_neg,one_div]
      apply inv_anti₀ (by positivity); linarith only [e]
    have h3 : l/2≤1-exp (-l) := by
      have h4 : 1/(1+l) ≤ 1-l/2 := (div_le_iff₀ (by positivity)).2
        (by nlinarith only [mul_nonneg hl.le (sub_nonneg.mpr hl1)])
      linarith only [h2,h4]
    have h4 := pow_le_pow_left₀ (show 0≤l/2 by positivity) h3 2
    exact (mul_le_mul_of_nonneg_right (show l^2/8≤(1-exp (-l))^2/2 by linarith only [h4]) (exp_pos _).le).trans h1
  have hplus := pos (x+δ) (by linarith)
  have hminus := pos (x-δ) (by linarith)
  have ht := mul_le_mul hplus hminus (by positivity) ((show 0≤l^2/8*exp (A*(x+δ)) by positivity).trans hplus)
  apply le_trans _ ht
  rw [mul_mul_mul_comm,←Real.exp_add]
  change l^4/64*exp (2*A*x) ≤ _
  rw [show A*(x+δ)+A*(x-δ)=2*A*x by ring]
  exact le_of_eq (by ring)

/-- Slice barrier in the manuscript's unscaled holomorphic normalization and Cardy measure. -/
theorem cardy_slice_barrier {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip,g (-z)=g z) {α B E r m δ : ℝ} (hα : 2≤α) (hB : 1≤B) (hE : 0≤E)
    (hsup : ∀ z ∈ unitStrip, ‖g z‖≤B) (hm : 0≤m) (hmr : m≤r) (hδ : 0≤δ) (hδr : δ≤r)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit)
    (hpeak : 1≤‖g m‖*exp (2*(4*π*α)*m))
    (hmass : (∫⁻ x in Ioi r,ENNReal.ofReal (‖g (x:ℂ)‖*cardyWeight α δ x)) ≤ ENNReal.ofReal E) :
    let A := 4*π*α
    let l := (criticalSlit-r)/4
    A*lossConstant*(2*l)*√l ≤ log B + log (1+64*E/l^5) + 1 := by
  let A := 4*π*α
  let l := (criticalSlit-r)/4
  let lo := r+l
  let f := fun z : ℂ => g z / (B:ℂ)
  have hB0 : 0<B := zero_lt_one.trans_le hB
  have hA : 0≤A := by
    dsimp [A]
    have : 0<α := by linarith
    positivity
  have hl : 0<l := div_pos (sub_pos.mpr hr1) (by norm_num)
  have hl1 : l≤1 := by
    have z := Real.self_le_sinh_iff.2 (show 0≤π*criticalSlit/2 by have := critical_slit_value.1; positivity)
    rw [critical_slit_value.2] at z
    have hh := mul_le_mul_of_nonneg_right Real.two_le_pi critical_slit_value.1.le
    dsimp [l]; linarith only [hr,z,hh,critical_slit_value.1]
  have fn (z : ℂ) : ‖f z‖=‖g z‖/B := by simp [f,Real.norm_eq_abs,abs_of_pos hB0]
  have hnorm (z : ℂ) : ‖f z‖≤‖g z‖ := by rw [fn]; exact div_le_self (norm_nonneg _) hB
  have fana : AnalyticOnNhd ℂ f unitStrip := hg.div_const
  have fe (z : ℂ) (hz : z∈unitStrip) : f (-z)=f z := by simp only [f,he z hz]
  have fs (z : ℂ) (hz : z∈unitStrip) : ‖f z‖≤1 := by rw [fn]; exact (div_le_one hB0).2 (hsup z hz)
  have gpos : 0<‖g m‖ := by by_contra! h; nlinarith only [hpeak,mul_nonpos_of_nonpos_of_nonneg h (exp_pos (2*(4*π*α)*m)).le]
  have peak : logLoss (f m) ≤ ENNReal.ofReal (2*A*m+log B) := by
    have fp : 0<‖f m‖ := by rw [fn]; positivity
    have hlog := Real.log_nonneg hpeak
    rw [Real.log_mul gpos.ne' (exp_pos _).ne',Real.log_exp] at hlog
    rw [logLoss,ite_eq_right (norm_pos_iff.mp fp),fn,Real.log_div gpos.ne' hB0.ne']
    exact ENNReal.ofReal_le_ofReal (by dsimp [A]; linarith)
  let N := 64*E/l^4
  let T := 1+64*E/l^5
  have ht : 1≤T := by dsimp [T]; exact le_add_of_nonneg_right (by positivity)
  have ht0 := zero_lt_one.trans_le ht
  have mass : (∫⁻ x in Ioi lo,ENNReal.ofReal (‖f (x:ℂ)‖*exp (2*A*x))) ≤ ENNReal.ofReal N := by
    have M (x : ℝ) (hx : x∈Ioi lo) :
        ENNReal.ofReal (‖f (x:ℂ)‖*exp (2*A*x)) ≤
          ENNReal.ofReal (64/l^4)*ENNReal.ofReal (‖g (x:ℂ)‖*cardyWeight α δ x) := by
      rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have H := cardy_weight_exterior hα hδ hl hl1 (show δ+l≤x by linarith only [hδr, show r+l<x from hx])
      have D : exp (2*A*x) ≤ (64/l^4)*cardyWeight α δ x := by
        have K := mul_le_mul_of_nonneg_left H (show 0≤64/l^4 by positivity)
        rw [←mul_assoc,show 64/l^4*(l^4/64)=1 by field_simp,one_mul] at K
        exact K
      calc
        _ ≤ ‖g (x:ℂ)‖*exp (2*A*x) := mul_le_mul_of_nonneg_right (hnorm _) (exp_pos _).le
        _ ≤ ‖g (x:ℂ)‖*((64/l^4)*cardyWeight α δ x) := mul_le_mul_of_nonneg_left D (norm_nonneg _)
        _ = _ := by ring
    have bound := lintegral_mono_ae (ae_restrict_of_forall_mem (μ:=volume) measurableSet_Ioi M)
    have gc : Continuous (fun x : ℝ => g (x:ℂ)) := continuous_iff_continuousAt.mpr
      fun x => (hg _ (by simp [unitStrip] : (x:ℂ)∈unitStrip)).continuousAt.comp Complex.continuous_ofReal.continuousAt
    have Wm : Measurable (fun x : ℝ => ENNReal.ofReal (‖g (x:ℂ)‖*cardyWeight α δ x)) := by
      apply ENNReal.measurable_ofReal.comp
      apply gc.norm.measurable.mul
      unfold cardyWeight chiral
      fun_prop
    rw [lintegral_const_mul _ Wm] at bound
    refine bound.trans ((mul_le_mul_right ((lintegral_mono_set (Ioi_subset_Ioi (show r≤lo by dsimp [lo]; linarith))).trans hmass) _).trans_eq ?_)
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [N]; ring
  have H := normalized_slice_barrier fana fe fs hA hm hmr hr hr1 (Real.log_nonneg hB)
    (show 0≤N by dsimp [N]; positivity) ht peak mass
  have ratio : N/(T*l) ≤ 1 := by
    apply (div_le_one (mul_pos ht0 hl)).2
    dsimp [N,T]
    field_simp
    nlinarith [pow_pos hl 5]
  exact H.trans (add_le_add_right ratio _)

end ModularTwelve
