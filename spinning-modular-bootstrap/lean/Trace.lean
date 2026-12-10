import Coordinates

namespace ModularTwelve
open Complex Real Metric Set Filter
open scoped Topology

noncomputable def stripRoot (x : ℝ) := (Real.exp (π*x/2)-1)/(Real.exp (π*x/2)+1)

theorem stripRoot_inverse (x : ℝ) : stripArg (stripRoot x : ℂ) = (x : ℂ) := by
  let e := Real.exp (π*x/2)
  have he : 0 < e := Real.exp_pos _
  have hd : e+1 ≠ 0 := by linarith
  have h1 : 1-(e-1)/(e+1) ≠ 0 := by
    intro h
    have eq := (div_eq_iff hd).1 (sub_eq_zero.mp h).symm
    linarith
  have h : (1+(e-1)/(e+1))/(1-(e-1)/(e+1))=e := by field_simp; ring
  have hc : cay (stripRoot x : ℂ) = (e : ℂ) := by
    unfold cay stripRoot
    exact_mod_cast h
  rw [stripArg, hc, ← Complex.ofReal_log he.le, ← Complex.ofReal_mul]
  congr 1
  dsimp [e]
  rw [Real.log_exp]
  field_simp

theorem stripRoot_square (x : ℝ) :
    (stripRoot x)^2=(Real.cosh (π*x/2)-1)/(Real.cosh (π*x/2)+1) := by
  rw [stripRoot, Real.cosh_eq, Real.exp_neg]
  have h0 := Real.exp_pos (π*x/2)
  have h1 : Real.exp (π*x/2)+1 ≠ 0 := by positivity
  have h2 : (Real.exp (π*x/2)+(Real.exp (π*x/2))⁻¹)/2+1 ≠ 0 := by positivity
  field_simp
  ring

/-- Identify the interior disk coordinate from its real value of 1-ζ². -/
theorem coord_at_real_den {v x : ℝ} {z : ℂ}
    (h : foldRadicand v z = ((Real.cosh (π*x/2))^2 : ℝ)) :
    foldedCoord v z = ((stripRoot x : ℂ)^2) := by
  have p := Real.cosh_pos (π*x/2)
  have hs : (foldRadicand v z).sqrt=(Real.cosh (π*x/2) : ℂ) := by
    rw [h, Complex.sqrt_of_nonneg (by exact_mod_cast sq_nonneg (Real.cosh (π*x/2)))]
    simp only [Complex.ofReal_re, Real.sqrt_sq p.le]
  change ((foldRadicand v z).sqrt-1)/((foldRadicand v z).sqrt+1) = _
  rw [hs, ← Complex.ofReal_pow, stripRoot_square]
  push_cast
  rfl

private theorem double_cosh (x : ℝ) :
    (1+Real.cosh (π*x))/2 = Real.cosh (π*x/2)^2 := by
  have h := Real.cosh_two_mul (π*x/2)
  rw [show 2*(π*x/2)=π*x by ring] at h
  linarith [Real.cosh_sq_sub_sinh_sq (π*x/2)]

theorem center_fold {v b m : ℝ} (hb : b^2=(v-Real.cosh (π*m))/(Real.cosh (π*m)+1)) :
    foldedCoord v (toHalf b 0) = (stripRoot m : ℂ)^2 := by
  apply coord_at_real_den
  have hp := Real.cosh_pos (π*m)
  have hd : 1+b^2 ≠ 0 := by positivity
  have hreal : ((1+v)/2)/(1+b^2) = (1+Real.cosh (π*m))/2 := by
    apply (div_eq_iff hd).2
    have h := (div_eq_iff (by linarith : Real.cosh (π*m)+1≠0)).mp hb.symm
    linarith
  rw [← double_cosh]
  simp only [foldRadicand, toHalf, cay, add_zero, sub_zero, div_one, mul_one, mul_pow, Complex.I_sq,
    mul_neg_one, sub_neg_eq_add]
  exact_mod_cast hreal

theorem wall_fold {v x y : ℝ} (hv : 1 ≤ v) (hy : y^2=(Real.cosh (π*x)-v)/(Real.cosh (π*x)+1)) :
    foldedCoord v (y : ℂ) = (stripRoot x : ℂ)^2 := by
  apply coord_at_real_den
  have hp := Real.cosh_pos (π*x)
  have ht := (div_eq_iff (by linarith : Real.cosh (π*x)+1 ≠ 0)).mp hy.symm
  have hd : 1-y^2 ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at ht
    linarith
  have hreal : ((1+v)/2)/(1-y^2) = (1+Real.cosh (π*x))/2 := by
    apply (div_eq_iff hd).2
    linarith
  rw [← double_cosh]
  unfold foldRadicand
  exact_mod_cast hreal

private theorem stripRoot_mem (x : ℝ) : (stripRoot x : ℂ)^2 ∈ ball (0 : ℂ) 1 := by
  have ep := Real.exp_pos (π*x/2)
  have den : 0 < Real.exp (π*x/2)+1 := by linarith
  have h : |stripRoot x| < 1 := by
    apply abs_lt.mpr
    constructor
    · apply (lt_div_iff₀ den).2; linarith
    · apply (div_lt_iff₀ den).2; linarith
  simp only [mem_ball,dist_zero_right,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [abs_nonneg (stripRoot x)]

private theorem wall_coord_cont {y v : ℝ} (hv : 1 ≤ v) (hy : y^2 < 1) :
    ContinuousAt (foldedCoord v) (y : ℂ) := by
  have h1 : 0 < ((1+v)/2)/(1-y^2) := div_pos (by linarith) (by linarith)
  have hd : 1-(y : ℂ)^2 ≠ 0 := by exact_mod_cast (by linarith : 1-y^2 ≠ 0)
  have hh : ContinuousAt (foldRadicand v) (y : ℂ) := by
    unfold foldRadicand
    fun_prop (disch := assumption)
  have he : foldRadicand v (y : ℂ) = ((((1+v)/2)/(1-y^2) : ℝ) : ℂ) := by
    unfold foldRadicand
    push_cast
    rfl
  have hr : 0 < (foldRadicand v (y : ℂ)).re := by rw [he]; exact h1
  have hs : ContinuousAt (fun z => (foldRadicand v z).sqrt) (y : ℂ) :=
    (Complex.continuousAt_sqrt (Or.inl hr.le)).comp hh
  have hp : 0 < ((foldRadicand v (y : ℂ)).sqrt).re := by
    rw [he, Complex.sqrt_of_nonneg (by exact_mod_cast h1.le), Complex.ofReal_re,Complex.ofReal_re]
    exact Real.sqrt_pos.mpr h1
  have hn : (foldRadicand v (y : ℂ)).sqrt+1≠0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  change ContinuousAt (fun z => ((foldRadicand v z).sqrt-1)/((foldRadicand v z).sqrt+1)) _
  exact (hs.sub continuousAt_const).div (hs.add continuousAt_const) hn

/-- The value at the center and the traces on both copies of the actual slit.
The trace is proved for every interior sequence whose half-plane coordinate tends to y. -/
theorem physical_traces {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip, g (-z)=g z) {M : ℝ} (hM : ∀ z ∈ unitStrip, ‖g z‖ ≤ M)
    {v b m : ℝ} (hv : 1 ≤ v) (hb : 0 < b)
    (hm : b^2=(v-Real.cosh (π*m))/(Real.cosh (π*m)+1)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 1) ∧ (∀ z ∈ ball 0 1, ‖G z‖ ≤ M) ∧ G 0 = g m ∧
      ∀ x y : ℝ, y^2=(Real.cosh (π*x)-v)/(Real.cosh (π*x)+1) →
      ∀ u : ℕ → ℂ, (∀ n, u n ∈ ball 0 1) →
        Tendsto (fun n => toHalf b (u n)) atTop (𝓝 (y : ℂ)) →
        Tendsto (fun n => G (u n)) atTop (𝓝 (g x)) := by
  obtain ⟨G, hg, hgM, hG⟩ := physical_disk_pullback ha he hM hv hb
  obtain ⟨H, hH, hh⟩ := strip_disk_descent g ha he
  refine ⟨G, hg, hgM, ?_, ?_⟩
  · simpa only [stripRoot_inverse] using hG 0 (by simp) (stripRoot m) (center_fold hm).symm
  · intro x y hy u hu hl
    have hp := Real.cosh_pos (π*x)
    have hy1 : y^2 < 1 := by rw [hy]; apply (div_lt_one (by linarith)).2; linarith
    have hf := (wall_coord_cont hv hy1).tendsto.comp hl
    have hcoord := wall_fold hv hy
    have hx : H (foldedCoord v (y : ℂ)) = g x := by
      rw [hcoord, hh _ (stripRoot_mem x) (stripRoot x) rfl, stripRoot_inverse]
    have ht := (hH _ (hcoord ▸ stripRoot_mem x)).continuousAt.tendsto.comp hf
    rw [hx] at ht
    apply ht.congr
    intro n
    let t := foldedCoord v (toHalf b (u n))
    have hr : t.sqrt^2=t := by rw [Complex.sqrt, ← Complex.cpow_mul_nat]; norm_num
    have hrp : 0 < (toHalf b (u n)).im := by
      simpa [toHalf, Complex.mul_im, Complex.mul_re] using mul_pos hb (cay_right (hu n))
    exact (hh _ (foldedCoord_disk hv hrp) _ hr).trans (hG _ (hu n) _ hr).symm

end ModularTwelve
