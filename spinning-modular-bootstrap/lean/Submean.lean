import Angles

namespace ModularTwelve
open Real Complex Set MeasureTheory Metric Filter
open scoped Topology Classical Interval

private theorem walldisplay {v b : ℝ} (hb : 0<b) {y : ℝ} (hy : y^2<1) (g : ℂ → ℂ) (K : ℝ) :
    (wallArc b).piecewise (fun t => clippedLog (g (wallX v (wallY b t)))) (fun _ => K) (wallAngle b y)
      = clippedLog (g (wallX v y)) := by
  obtain ⟨hn,he⟩ := wallAngle_inverse hb y
  have him : (wallY b (wallAngle b y))^2 < 1 := by rw [he]; exact hy
  have hm : wallAngle b y ∈ wallArc b := ⟨hn,him⟩
  unfold Set.piecewise
  split
  · exact congrArg (fun u : ℝ => clippedLog (g (wallX v u))) he
  · contradiction

private theorem clipped_bounds {g : ℂ → ℂ} {M : ℝ} (hb : ∀ z ∈ unitStrip, ‖g z‖ ≤ M) (x : ℝ) :
    0 ≤ clippedLog (g (x : ℂ)) ∧ clippedLog (g (x : ℂ)) ≤ Real.log (max 1 M) := by
  refine ⟨Real.log_nonneg (le_max_left _ _),Real.log_le_log (by positivity : 0<max 1 ‖g (x : ℂ)‖) ?_⟩
  exact max_le_max_left 1 (hb _ (by simp [unitStrip]))

private theorem interval_bounded {f : ℝ → ℝ} (h : Measurable f) {K : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ K) (a b : ℝ) : IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_const (c:=K)).mono_fun' h.aestronglyMeasurable
  apply ae_of_all
  intro x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf x).1] using (hf x).2

/-- Quantitative strip inequality for the real folded Cauchy trace, uniformly in all
symmetric truncations inside the slit arcs. -/
theorem truncated_wall_deficit {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip, g (-z)=g z) {M : ℝ} (hM : ∀ z ∈ unitStrip, ‖g z‖ ≤ M)
    {v b m R : ℝ} (hv : 1 ≤ v) (hb : 0 < b) (hR : 0 ≤ R) (h1 : R < 1)
    (hm : b^2=(v-Real.cosh (π*m))/(Real.cosh (π*m)+1)) :
    (∫ y in 0..R, (Real.log (max 1 M)-clippedLog (g (wallX v y)))*cauchy b y) ≤
    Real.log (max 1 M)-clippedLog (g m) := by
  let K := Real.log (max 1 M)
  have hK : 0 ≤ K := Real.log_nonneg (le_max_left _ _)
  let B := (wallArc b).piecewise (fun θ => clippedLog (g (wallX v (wallY b θ)))) (fun _=>K)
  let D := fun θ => K-B θ
  have br (t : ℝ) : 0 ≤ B t ∧ B t ≤ K := by
    by_cases h : t ∈ wallArc b
    · simpa [B,h] using clipped_bounds hM (wallX v (wallY b t))
    · simp [B,h,hK]
  have dr (t : ℝ) : 0 ≤ D t ∧ D t ≤ K := ⟨sub_nonneg.mpr (br t).2,sub_le_self _ (br t).1⟩
  have gc : Continuous (fun x : ℝ => g (x : ℂ)) := continuous_iff_continuousAt.mpr
    fun x => (ha _ (by simp [unitStrip] : (x:ℂ) ∈ unitStrip)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have ym : Measurable (wallY b) := by unfold wallY toHalf cay circleMap; fun_prop
  have wm : Measurable (wallX v) := by unfold wallX; fun_prop
  have notM : MeasurableSet {θ : ℝ | circleMap 0 1 θ ≠ 1} :=
    ((measurableSet_singleton (1:ℂ)).preimage (continuous_circleMap 0 1).measurable).compl
  have arcM : MeasurableSet (wallArc b) := by
    change MeasurableSet ({θ : ℝ | circleMap 0 1 θ ≠ 1} ∩ {θ : ℝ | (wallY b θ)^2 < 1})
    exact notM.inter (measurableSet_lt (ym.pow_const (2:ℕ)) (measurable_const : Measurable (fun _ : ℝ => (1:ℝ))))
  have lm : Measurable clippedLog := by unfold clippedLog; fun_prop
  have bm : Measurable B := (lm.comp (gc.measurable.comp (wm.comp ym))).piecewise arcM measurable_const
  have dm : Measurable D := measurable_const.sub bm
  have angleM : Measurable (wallAngle b) := by unfold wallAngle; fun_prop
  have ang (y : ℝ) : 0 < wallAngle b y ∧ wallAngle b y < 2*π := by
    have ht := Real.arctan_mem_Ioo (y/b)
    dsimp [wallAngle]
    constructor <;> linarith [ht.1,ht.2]
  have mono : wallAngle b (-R) ≤ wallAngle b R := by
    dsimp [wallAngle]
    have harg : -R/b ≤ R/b := div_le_div_of_nonneg_right (by linarith) hb.le
    linarith [Real.arctan_strictMono.monotone harg]
  have localI := intervalIntegral.integral_mono_interval
    (ang (-R)).1.le mono (ang R).2.le (ae_of_all _ fun t => (dr t).1) (interval_bounded dm dr 0 (2*π))
  have E : ∀ y, D (wallAngle b (-y))=D (wallAngle b y) := by
    intro y
    obtain ⟨hn,hi⟩ := wallAngle_inverse hb y
    obtain ⟨hn',hi'⟩ := wallAngle_inverse hb (-y)
    by_cases h : y^2<1
    · have h' : (-y)^2<1 := by simpa using h
      simp only [D,B,walldisplay hb h,walldisplay hb h']
      simp [wallX]
    · have out : wallAngle b y ∉ wallArc b := fun hh => h (hi ▸ hh.2)
      have out' : wallAngle b (-y) ∉ wallArc b := fun hh => h (by simpa [hi'] using hh.2)
      simp [D,B,out,out']
  have jacI : IntervalIntegrable (fun y => D (wallAngle b y)*(2*b/(b^2+y^2))) volume 0 R := by
    apply interval_bounded ((dm.comp angleM).mul (by fun_prop)) (K:=K*(2/b))
    intro y
    have hd : 0 < b^2+y^2 := by positivity
    have hj : 2*b/(b^2+y^2) ≤ 2/b := by
      rw [div_le_div_iff₀ hd hb]
      nlinarith [sq_nonneg y]
    have hj0 : 0≤2*b/(b^2+y^2) := by positivity
    exact ⟨mul_nonneg (dr _).1 hj0, mul_le_mul (dr _).2 hj hj0 hK⟩
  have az := symmetric_angle_transport hb D E jacI
  have eq : (∫ y in 0..R, D (wallAngle b y)*cauchy b y) =
      ∫ y in 0..R, (K-clippedLog (g (wallX v y)))*cauchy b y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hR] at hy
    have h : y^2<1 := by nlinarith [mul_pos (sub_pos.mpr (hy.2.trans_lt h1)) (by linarith [hy.1] : 0<1+y)]
    simp [D,B,walldisplay hb h]
  rw [← eq, ← az]
  have hbnd := physical_strip_submean ha he hM hv hb hm
  change clippedLog (g m) ≤ (2*π)⁻¹ * (∫ t in 0..2*π, B t) at hbnd
  have hsub : (∫ θ in 0..2*π,D θ) = (2*π)*K - (∫ t in 0..2*π,B t) := by
    rw [show D = fun θ => K-B θ by rfl,intervalIntegral.integral_sub intervalIntegrable_const (interval_bounded bm br _ _)]
    simp [intervalIntegral.integral_const,smul_eq_mul]
  rw [hsub] at localI
  have hm2 := mul_le_mul_of_nonneg_left localI (inv_nonneg.mpr Real.two_pi_pos.le)
  apply hm2.trans
  rw [mul_sub,← mul_assoc,inv_mul_cancel₀ Real.two_pi_pos.ne',one_mul]
  linarith

end ModularTwelve
