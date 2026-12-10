import Trace
import Exhaustion

namespace ModularTwelve
open Complex Real Metric Set Filter MeasureTheory
open scoped Topology Interval Classical

noncomputable def wallY (b θ : ℝ) := (toHalf b (circleMap 0 1 θ)).re

noncomputable def wallX (v y : ℝ) :=
  let t := (v+y^2)/(1-y^2)
  Real.log (t+√(t^2-1))/π

def wallArc (b : ℝ) := {θ : ℝ | circleMap 0 1 θ ≠ 1 ∧ (wallY b θ)^2 < 1}

theorem wallX_relation {v y : ℝ} (hv : 1 ≤ v) (hy : y^2<1) :
    y^2 = (Real.cosh (π*wallX v y)-v)/(Real.cosh (π*wallX v y)+1) := by
  let t := (v+y^2)/(1-y^2)
  have den : 0 < 1-y^2 := sub_pos.mpr hy
  have ht : 1 ≤ t := (le_div_iff₀ den).2 (by nlinarith [sq_nonneg y])
  let a := √(t^2-1)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hs : a^2=t^2-1 := Real.sq_sqrt (by nlinarith)
  have h0 : 0 < t+a := by linarith
  have hinv : (t+a)⁻¹=t-a := by rw [← one_div,div_eq_iff h0.ne']; nlinarith
  have aux : Real.cosh (π*wallX v y)=t := by
    change Real.cosh (π*(Real.log (t+a)/π))=t
    rw [show π*(Real.log (t+a)/π)=Real.log (t+a) by field_simp,
      Real.cosh_eq,Real.exp_neg,Real.exp_log h0,hinv]
    ring
  rw [aux]
  have hh : t*(1-y^2)=v+y^2 := (div_mul_cancel₀ _ den.ne')
  apply (eq_div_iff (by linarith : t+1≠0)).2
  linarith

private theorem real_half_boundary (b θ : ℝ) : toHalf b (circleMap 0 1 θ) = (wallY b θ : ℂ) := by
  let z := circleMap 0 1 θ
  have h : ‖z‖ = 1 := by simp [z]
  have hs : z.re*z.re+z.im*z.im=1 := by
    simp only [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]
  have num : (1+z.re)*(1-z.re)+z.im*(-z.im)=0 := by nlinarith
  have hc : (cay z).re=0 := by
    simp only [cay,Complex.div_re,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,zero_sub,zero_add,← add_div,num,zero_div]
  apply Complex.ext
  · rfl
  · change (toHalf b z).im = 0
    simp [toHalf,Complex.mul_im,Complex.mul_re,hc]

/-- The slit-strip submean for a bounded even holomorphic function, expressed as an
ordinary angular integral of its physical real-slit trace and its horizontal wall bound. -/
theorem physical_strip_submean {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip, g (-z)=g z) {M : ℝ} (hM : ∀ z ∈ unitStrip, ‖g z‖ ≤ M)
    {v b m : ℝ} (hv : 1 ≤ v) (hb : 0 < b)
    (hm : b^2=(v-Real.cosh (π*m))/(Real.cosh (π*m)+1)) :
    clippedLog (g m) ≤ (2*π)⁻¹ * ∫ θ in 0..2*π,
      (wallArc b).piecewise (fun t => clippedLog (g (wallX v (wallY b t))))
        (fun _ => Real.log (max 1 M)) θ := by
  obtain ⟨G,hG,hGM,hzero,htr⟩ := physical_traces ha he hM hv hb hm
  let r := fun n : ℕ => 1-(1/2 : ℝ)^n/2
  have hr (n : ℕ) : 0 < r n ∧ r n < 1 := by
    have hn := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) (n:=n)
    have hp : 0 < (1/2 : ℝ)^n := by positivity
    dsimp [r]; constructor <;> linarith
  have rz : Tendsto r atTop (𝓝 1) := by
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).div_const 2
    simpa [r] using (tendsto_const_nhds (x:=(1:ℝ))).sub hz
  have ym : Measurable (wallY b) := by unfold wallY toHalf cay circleMap; fun_prop
  have hnot : MeasurableSet {θ : ℝ | circleMap 0 1 θ ≠ 1} := ((measurableSet_singleton (1:ℂ)).preimage (continuous_circleMap 0 1).measurable).compl
  have sm : MeasurableSet (wallArc b) := by
    unfold wallArc
    change MeasurableSet ({θ : ℝ | circleMap 0 1 θ ≠ 1} ∩ {θ : ℝ | (wallY b θ)^2 < 1})
    exact hnot.inter (measurableSet_lt (ym.pow_const (2:ℕ)) (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))))
  rw [← hzero]
  apply radial_sector_submean hG hGM r hr _ sm
  apply ae_of_all
  intro θ _ hθ
  obtain ⟨hn,hy⟩ := hθ
  let u := fun n => circleMap 0 (r n) θ
  have hu (n : ℕ) : u n ∈ ball 0 1 := by simpa [u,abs_of_pos (hr n).1] using (hr n).2
  apply htr _ _ (wallX_relation hv hy) u hu
  have hcu : Continuous (fun t : ℝ => circleMap 0 t θ) := by unfold circleMap; fun_prop
  have ht : ContinuousAt (toHalf b) (circleMap 0 1 θ) := by
    have hd : 1-circleMap 0 1 θ≠0 := sub_ne_zero.mpr hn.symm
    unfold toHalf cay
    fun_prop (disch := assumption)
  rw [← real_half_boundary]
  exact ht.tendsto.comp ((hcu.continuousAt (x:=1)).tendsto.comp rz)

end ModularTwelve
