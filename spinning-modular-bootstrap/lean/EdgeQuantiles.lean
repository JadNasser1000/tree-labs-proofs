import MidpointMass
import WitnessSites
import Mathlib.Analysis.Calculus.LHopital

namespace ModularTwelve
open Real MeasureTheory Set Filter
open scoped Topology

noncomputable def edgeDensityCoefficient : ℝ :=
  (2/π)*√((cosh (π*spinEdge)*π)/2)
noncomputable def edgeCountCoefficient : ℝ := (4/9)*edgeDensityCoefficient

private theorem edge_eq : sinh (π*spinEdge)=1 := by
  rw [spinEdge,mul_div_assoc']; exact critical_slit_value.2

private theorem edge_inv_cont : Continuous edgeInverse :=
  (continuousOn_arcosh.comp_continuous (f:=fun x : ℝ => max 1 (sinh (π*x)))
    (by fun_prop) (fun x => show 1≤max 1 (sinh (π*x)) from le_max_left _ _)).div_const π

private theorem edge_zero : edgeInverse spinEdge=0 := by
  simp [edgeInverse,edge_eq,arcosh_zero]

private theorem inverse_spec {t : ℝ} (tp : 0<t) :
    0<edgeInverse (spinEdge+t) ∧
    cosh (π*edgeInverse (spinEdge+t))=sinh (π*(spinEdge+t)) := by
  have inc : 1<sinh (π*(spinEdge+t)) := by
    rw [←edge_eq,sinh_lt_sinh]; nlinarith only [mul_pos pi_pos tp]
  unfold edgeInverse
  rw [max_eq_right inc.le, mul_div_cancel₀ _ pi_ne_zero]
  exact ⟨div_pos (arcosh_pos inc) pi_pos,cosh_arcosh inc.le⟩

/-- Exact square-root density of the original counting law at its first edge. -/
theorem edge_inverse_sqrt_limit :
    Tendsto (fun t : ℝ => edgeInverse (spinEdge+t)/√t) (𝓝[>] 0) (𝓝 edgeDensityCoefficient) := by
  let z (t : ℝ) := π*edgeInverse (spinEdge+t)/2
  have Z : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    have H : Continuous z := ((edge_inv_cont.comp (continuous_const.add continuous_id)).const_mul π).div_const 2
    simpa [z,edge_zero] using (H.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have d : HasDerivAt (fun u : ℝ => sinh (π*u)) (cosh (π*spinEdge)*π) spinEdge := by
    simpa using ((hasDerivAt_id spinEdge).const_mul π).sinh
  have mono : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
  have slope : Tendsto (fun t : ℝ => (sinh (π*(spinEdge+t))-1)/t) (𝓝[>] 0) (𝓝 (cosh (π*spinEdge)*π)) := by
    simpa only [edge_eq,smul_eq_mul,div_eq_inv_mul] using d.tendsto_slope_zero.mono_left mono
  have rad := (slope.div_const 2).sqrt
  have zl (t : ℝ) (tp : 0<t) : 0<z t := by dsimp only [z]; have := (inverse_spec tp).1; positivity
  have corr : Tendsto (fun t : ℝ => z t/sinh (z t)) (𝓝[>] 0) (𝓝 1) := by
    have L : Tendsto (fun t => (cosh (z t))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((continuous_cosh.tendsto 0).comp Z).inv₀ (by simp)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      rw [←one_div,div_le_div_iff₀ (cosh_pos _) (sinh_pos_iff.mpr (zl t ht)),one_mul]
      exact sinh_le_mul_cosh (zl t ht).le
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      exact (div_le_one (sinh_pos_iff.mpr (zl t ht))).mpr (self_le_sinh_iff.mpr (zl t ht).le)
  have H := (corr.mul rad).const_mul (2/π)
  simp only [one_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t (tp : 0<t)
  have c := (inverse_spec tp).2
  rw [show π*edgeInverse (spinEdge+t)=2*z t by dsimp [z]; ring,cosh_two_mul] at c
  have P : sinh (π*(spinEdge+t))-1=2*(sinh (z t))^2 := by linarith only [c,cosh_sq_sub_sinh_sq (z t)]
  change (2/π)*(z t/sinh (z t)*√(((sinh (π*(spinEdge+t))-1)/t)/2))=_
  rw [P,show 2*sinh (z t)^2/t/2=sinh (z t)^2/t by ring,
    sqrt_div (sq_nonneg _) _,sqrt_sq (sinh_pos_iff.mpr (zl t tp)).le]
  have s := sinh_pos_iff.mpr (zl t tp)
  have q := sqrt_pos.mpr tp
  field_simp
  dsimp only [z]; ring

private theorem count_deriv (u : ℝ) :
    HasDerivAt spinCount ((2/3)*edgeInverse u) u := by
  have c := edge_inv_cont.const_mul (2/3:ℝ)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

/-- Integrated edge density, including its normalization. -/
theorem edge_count_limit :
    Tendsto (fun t : ℝ => spinCount (spinEdge+t)/(t*√t)) (𝓝[>] 0) (𝓝 edgeCountCoefficient) := by
  have C : Tendsto (fun t : ℝ => spinCount (spinEdge+t)) (𝓝[>] 0) (𝓝 0) := by
    have ct : Continuous spinCount := continuous_iff_continuousAt.mpr (fun y => (count_deriv y).continuousAt)
    have ct2 : Continuous (fun t : ℝ => spinCount (spinEdge+t)) := ct.comp (continuous_const.add continuous_id)
    simpa only [add_zero,show spinCount spinEdge=0 by simp [spinCount]] using (ct2.tendsto 0).mono_left nhdsWithin_le_nhds
  have T : Tendsto (fun t : ℝ => t*√t) (𝓝[>] 0) (𝓝 0) := by
    have H : Continuous (fun t : ℝ => t*√t) := by fun_prop
    simpa using (H.tendsto 0).mono_left nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun t => (2/3)*edgeInverse (spinEdge+t))
    (g':=fun t => (3/2)*√t) _ _ _ C T
  · exact (edge_inverse_sqrt_limit.const_mul (4/9:ℝ)).congr (fun t => by ring)
  · filter_upwards with t
    simpa [Function.comp_def] using (count_deriv (spinEdge+t)).comp t ((hasDerivAt_id t).const_add spinEdge)
  · filter_upwards [self_mem_nhdsWithin] with t (tp : 0<t)
    have D := (hasDerivAt_id t).mul (hasDerivAt_sqrt tp.ne')
    have q := sqrt_pos.mpr tp
    convert D using 1
    · rfl
    · simp only [id_eq,one_mul]; field_simp; nlinarith only [sq_sqrt tp.le]
  · filter_upwards [self_mem_nhdsWithin] with t (tp : 0<t)
    have q := sqrt_pos.mpr tp; positivity

private theorem fixed_site_tendsto (n : ℕ) :
    Tendsto (fun d => spinSite d n) atTop (𝓝[>] spinEdge) := by
  have zero : Tendsto (fun d : ℝ => √((3*((n:ℝ)+7/4))/d)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.const_mul (3*((n:ℝ)+7/4))).sqrt)
  have upper := zero.const_add spinEdge
  rw [add_zero] at upper
  have bound : Tendsto (fun d => spinSite d n) atTop (𝓝 spinEdge) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd using (spin_site_spec hd n).1.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
      have H := spin_site_spec hd n
      have B := (spin_count_increment (le_refl spinEdge) H.1.le).1
      rw [show spinCount spinEdge=0 by simp [spinCount],sub_zero,H.2] at B
      have b := le_sqrt_of_sq_le (show (spinSite d n-spinEdge)^2≤3*((n:ℝ)+7/4)/d by linarith only [B,show 3*((n:ℝ)+7/4)/d=3*(((n:ℝ)+7/4)/d) by ring])
      linarith only [b]
  exact tendsto_nhdsWithin_iff.mpr ⟨bound,by filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd using (spin_site_spec hd n).1⟩

/-- On every fixed cell the charge-rescaled quantile has its exact first-order
asymptote, with the quantile index and omission of the first site preserved. -/
theorem fixed_edge_quantile (n : ℕ) :
    Tendsto (fun d : ℝ => d^(2/3:ℝ)*(spinSite d n-spinEdge)) atTop
      (𝓝 ((((n:ℝ)+7/4)/edgeCountCoefficient)^(2/3:ℝ))) := by
  let t (d : ℝ) := spinSite d n-spinEdge
  have X := tendsto_nhdsWithin_iff.mp (fixed_site_tendsto n)
  have Z : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [t] using X.1.sub_const spinEdge,by filter_upwards [X.2] with d hd using sub_pos.mpr (show spinEdge<spinSite d n from hd)⟩
  have cp : 0<edgeCountCoefficient := by unfold edgeCountCoefficient edgeDensityCoefficient; positivity
  have H := tendsto_const_nhds (x:=((n:ℝ)+7/4)) |>.div (edge_count_limit.comp Z) cp.ne'
  have R := H.rpow_const (Or.inr (by norm_num : (0:ℝ)≤2/3))
  apply R.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  have sp := spin_site_spec hd n
  have tp : 0<t d := sub_pos.mpr sp.1
  change (((n:ℝ)+7/4)/(spinCount (spinEdge+t d)/(t d*√(t d))))^(2/3:ℝ)=_
  rw [show spinEdge+t d=spinSite d n by dsimp [t]; ring,sp.2]
  have eq : ((n:ℝ)+7/4)/((((n:ℝ)+7/4)/d)/(t d*√(t d)))= d*(t d*√(t d)) := by
    have q := sqrt_pos.mpr tp; have np : 0<(n:ℝ)+7/4 := by positivity
    field_simp
  rw [eq,mul_rpow hd.le (mul_nonneg tp.le (sqrt_nonneg _)),sqrt_eq_rpow,
    show t d*(t d)^((1:ℝ)/2)=(t d)^(3/2:ℝ) by rw [show (3/2:ℝ)=1+1/2 by norm_num,rpow_add tp,rpow_one],
    ←rpow_mul tp.le]
  norm_num [t]

end ModularTwelve
