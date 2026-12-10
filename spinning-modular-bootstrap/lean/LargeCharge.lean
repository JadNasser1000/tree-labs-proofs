import PairMassGrid
import SiteDiscrepancy
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace ModularTwelve
open Real Set Filter MeasureTheory
open scoped Topology ENNReal

/-- Inverse of the continuous positive-axis zero law in its counting coordinate. -/
noncomputable def continuousSite (s : ℝ) := if hs : 0<s then Classical.choose (spin_quantile_exists hs).exists else spinEdge

theorem continuous_site_spec {s : ℝ} (hs : 0<s) : spinEdge<continuousSite s ∧ spinCount (continuousSite s)=s := by
  simpa [continuousSite,hs] using Classical.choose_spec (spin_quantile_exists hs).exists

private theorem strict_count_at_edge : StrictMonoOn spinCount (Ici spinEdge) := by
  intro u hu v _ uv
  have H := (spin_count_increment hu uv.le).1
  linarith only [H,sq_pos_of_pos (sub_pos.mpr uv)]

/-- Convergence of the actual charge-dependent sites in the continuum counting coordinate. -/
theorem macroscopic_site_limit {s : ℝ} (hs : 0<s) :
    Tendsto (fun d : ℝ => spinSite d (⌊d*s⌋₊+1)) atTop (𝓝 (continuousSite s)) := by
  let n (d : ℝ) := ⌊d*s⌋₊+1
  have spec := continuous_site_spec hs
  have L (v : ℝ) : Tendsto (fun d : ℝ => s+v/d) atTop (𝓝 s) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using (tendsto_inv_atTop_zero.const_mul v).const_add s
  have count : Tendsto (fun d : ℝ => ((n d:ℝ)+7/4)/d) atTop (𝓝 s) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (L (7/4)) (L (11/4))
    all_goals filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    · rw [add_div' _ _ d hd.ne',div_le_div_iff_of_pos_right hd]
      have h := Nat.lt_floor_add_one (d*s)
      simp only [n,Nat.cast_add,Nat.cast_one]
      linarith only [h]
    · rw [add_div' _ _ d hd.ne',div_le_div_iff_of_pos_right hd]
      have h := Nat.floor_le (mul_nonneg hd.le hs.le)
      simp only [n,Nat.cast_add,Nat.cast_one]
      linarith only [h]
  apply tendsto_order.2
  constructor
  · intro v hv
    by_cases below : v<spinEdge
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
      exact below.trans (spin_site_spec hd _).1
    have H := strict_count_at_edge (le_of_not_gt below) spec.1.le hv
    rw [spec.2] at H
    filter_upwards [count.eventually_const_lt H,eventually_gt_atTop (0:ℝ)] with d h hd
    rw [←(spin_site_spec hd (n d)).2] at h
    exact (strict_count_at_edge.lt_iff_lt (le_of_not_gt below) (spin_site_spec hd (n d)).1.le).mp h
  · intro v hv
    have H := strict_count_at_edge spec.1.le (spec.1.trans hv).le hv
    rw [spec.2] at H
    filter_upwards [count.eventually_lt_const H,eventually_gt_atTop (0:ℝ)] with d h hd
    rw [←(spin_site_spec hd (n d)).2] at h
    exact (strict_count_at_edge.lt_iff_lt (spin_site_spec hd (n d)).1.le (spec.1.trans hv).le).mp h

/-- The detuned factors converge along any converging family of real evaluation points. -/
theorem macroscopic_pair_limit {s u : ℝ} (hs : 0<s) {x : ℝ → ℝ} (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun d : ℝ => detunedPair d (x d) ⌊d*s⌋₊) atTop (𝓝 (sitePair u (continuousSite s) 0)) := by
  let n (d : ℝ) := ⌊d*s⌋₊+1
  let δ (d : ℝ) := (spinSite d (n d+1)-spinSite d (n d))/4
  have sq : Tendsto (fun d : ℝ => √(3/d)/4) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,sqrt_zero,zero_mul] using ((tendsto_inv_atTop_zero.const_mul (3:ℝ)).sqrt).div_const 4
  have det : Tendsto δ atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sq
    all_goals filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    · dsimp [δ]; linarith only [(spin_site_spacing hd (n d)).1]
    · dsimp [δ]; linarith only [(spin_site_spacing hd (n d)).2]
  have y := (macroscopic_site_limit hs).const_mul π
  have X := (continuous_cosh.tendsto _).comp (hx.const_mul π)
  have a := ((continuous_cosh.tendsto _).comp y).mul ((continuous_cos.tendsto _).comp (det.const_mul π))
  have b := ((continuous_sinh.tendsto _).comp y).mul ((continuous_sin.tendsto _).comp (det.const_mul π))
  have nd : (cosh (π*u)+cosh (π*continuousSite s)*cos (π*0))^2+(sinh (π*continuousSite s)*sin (π*0))^2≠0 := by simp only [mul_zero,cos_zero,sin_zero,mul_one,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]; positivity
  exact (((X.sub a).pow 2).add (b.pow 2)).div (((X.add a).pow 2).add (b.pow 2)) nd

/-- The continuum logarithmic potential is a lower bound on charge-normalized log loss
for the explicit detuned product. The evaluation point may move with d. -/
theorem macroscopic_log_potential {u : ℝ} {x : ℝ → ℝ} (hx : Tendsto x atTop (𝓝 u)) :
    (∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal (-log (sitePair u (continuousSite s) 0))) ≤
      liminf (fun d : ℝ => ENNReal.ofReal (-log (∏' n,detunedPair d (x d) n)/d)) atTop := by
  let F (d : ℝ) := pairMassStep 0 d (fun n => -log (detunedPair d (x d) n))
  let K (s : ℝ) := ENNReal.ofReal (-log (sitePair u (continuousSite s) 0))
  have fat := lintegral_liminf_le (u:=(atTop:Filter ℝ)) (μ:=volume) (f:=F) (fun _ => pair_mass_step_measurable _ _ _)
  have lim (s : ℝ) (sp : 0<s) : K s ≤ liminf (fun d => F d s) atTop := by
    by_cases z : sitePair u (continuousSite s) 0=0
    · simp [K,z]
    have p := macroscopic_pair_limit sp hx
    have ret := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((Real.continuousAt_log z).tendsto.comp p).neg)
    have eq : (fun d : ℝ => F d s)=ᶠ[atTop] (fun d => ENNReal.ofReal (-log (detunedPair d (x d) ⌊d*s⌋₊))) := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
      simpa only [zero_add] using pair_mass_step_value (a:=0) (D:=d) (t:=s) hd (by positivity) (fun n => -log (detunedPair d (x d) n))
    have H : Tendsto (fun d : ℝ => F d s) atTop (𝓝 (K s)) := ret.congr' eq.symm
    exact H.liminf_eq.ge
  have cmp : (∫⁻ s in Ioi (0:ℝ),K s)≤∫⁻ s : ℝ,liminf (fun d => F d s) atTop := by
    apply le_trans (lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_Ioi (a:=(0:ℝ))) fun s hs => lim s hs)) (setLIntegral_le_lintegral _ _)
  have eq : (fun d => ∫⁻ s : ℝ,F d s)=ᶠ[atTop] (fun d : ℝ => ENNReal.ofReal (-log (∏' n,detunedPair d (x d) n)/d)) := by
    filter_upwards [eventually_ge_atTop (39:ℝ)] with d hd
    have nn (n : ℕ) : 0≤ -log (detunedPair d (x d) n) :=
      neg_nonneg.mpr (Real.log_nonpos (detuned_pair_bounds hd _ _).1.le (detuned_pair_bounds hd _ _).2.1)
    have H := detuned_log_sum hd (x d)
    change (∫⁻ s : ℝ,pairMassStep _ _ _ s)=_
    rw [pair_mass_step_integral _ nn H.1,H.2]
  exact (cmp.trans fat).trans_eq (liminf_congr eq)

/-- The logarithmic potential upper estimate in the manuscript's physical site
variable y, with the original density (2/3) arcosh(sinh(π y))/π. -/
theorem large_charge_real_product_potential {u : ℝ} {x : ℝ → ℝ} (hx : Tendsto x atTop (𝓝 u)) :
    (∫⁻ y in Ioi spinEdge,ENNReal.ofReal ((2/3:ℝ)*edgeInverse y)*
        ENNReal.ofReal (-log (sitePair u y 0))) ≤
      liminf (fun d : ℝ => ENNReal.ofReal (-log (∏' n,detunedPair d (x d) n)/d)) atTop := by
  let ρ := fun y : ℝ => (2/3:ℝ)*edgeInverse y
  let K := fun s : ℝ => ENNReal.ofReal (-log (sitePair u (continuousSite s) 0))
  have cc : Continuous ρ := (show Continuous edgeInverse from
    (continuousOn_arcosh.comp_continuous (f:=fun y : ℝ => max 1 (sinh (π*y))) (by fun_prop)
      (fun y => show 1≤max 1 (sinh (π*y)) from le_max_left _ _)).div_const π).const_mul _
  have zero : spinCount spinEdge=0 := by simp [spinCount]
  have pos (y : ℝ) (hy : spinEdge<y) : 0<spinCount y := zero ▸ strict_count_at_edge (le_refl spinEdge) hy.le hy
  have inv (y : ℝ) (hy : spinEdge<y) : continuousSite (spinCount y)=y := by
    obtain ⟨ey,eq⟩ := continuous_site_spec (pos y hy)
    exact strict_count_at_edge.injOn ey.le hy.le eq
  have image : spinCount '' Ioi spinEdge=Ioi 0 := by
    ext v
    constructor
    · rintro ⟨y,hy,rfl⟩; exact pos y hy
    · intro hv; exact ⟨_,(continuous_site_spec hv).1,(continuous_site_spec hv).2⟩
  have deriv (y : ℝ) (_ : y∈Ioi spinEdge) : HasDerivWithinAt spinCount (ρ y) (Ioi spinEdge) y := by
    exact (intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable (μ:=volume) spinEdge y)
      cc.stronglyMeasurable.stronglyMeasurableAtFilter cc.continuousAt).hasDerivWithinAt
  have changeVar := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi deriv
    (strict_count_at_edge.injOn.mono (Ioi_subset_Ici_self)) K
  rw [image] at changeVar
  have eq := setLIntegral_congr_fun (μ:=volume) (s:=Ioi spinEdge) measurableSet_Ioi
    (f:=fun y : ℝ => ENNReal.ofReal |ρ y| *K (spinCount y))
    (g:=fun y : ℝ => ENNReal.ofReal (ρ y)*ENNReal.ofReal (-log (sitePair u y 0))) (fun y hy => by
      have non : 0≤ρ y := mul_nonneg (by norm_num) (div_nonneg (Real.arcosh_nonneg (le_max_left _ _)) pi_pos.le)
      dsimp only [K]; rw [inv y hy,abs_of_nonneg non])
  rw [eq] at changeVar
  rw [←changeVar]
  exact macroscopic_log_potential hx

end ModularTwelve

