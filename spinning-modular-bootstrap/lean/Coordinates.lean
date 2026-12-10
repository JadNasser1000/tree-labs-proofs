import Fold
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace ModularTwelve
open Complex Metric Set
open scoped Topology
noncomputable def cay (z : ℂ) := (1+z)/(1-z)
noncomputable def stripArg (z : ℂ) := ((2/Real.pi : ℝ) : ℂ)*Complex.log (cay z)
def unitStrip := {z : ℂ | |z.im| < 1}

theorem cay_right {z : ℂ} (hz : z ∈ ball 0 1) : 0 < (cay z).re := by
  have h : ‖z‖ < 1 := by simpa using hz
  have hn : 1-z ≠ 0 := by
    intro e
    have := sub_eq_zero.mp e
    simp [← this] at h
  have hh := Complex.normSq_pos.mpr hn
  have h2 : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [Complex.normSq_apply] at h2
  simp only [cay, Complex.div_re, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, zero_add, zero_sub]
  rw [← add_div]
  apply div_pos _ hh
  nlinarith

theorem stripArg_mem {z : ℂ} (hz : z ∈ ball 0 1) : stripArg z ∈ unitStrip := by
  have hp : 0 < 2/Real.pi := by positivity
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (cay_right hz))
  change |(stripArg z).im| < 1
  rw [stripArg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.log_im, abs_mul, abs_of_pos hp]
  calc
    _ < (2/Real.pi)*(Real.pi/2) := mul_lt_mul_of_pos_left h hp
    _ = 1 := by field_simp

theorem strip_disk_descent (g : ℂ → ℂ) (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip, g (-z) = g z) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (ball 0 1) ∧
      ∀ z ∈ ball 0 1, ∀ w : ℂ, w^2=z → H z = g (stripArg w) := by
  apply even_disk_descent
  · intro z hz
    have h : ‖z‖ < 1 := by simpa using hz
    have hn : 1-z ≠ 0 := by intro e; simp [← sub_eq_zero.mp e] at h
    have hc : AnalyticAt ℂ cay z := by
      unfold cay
      fun_prop (disch := assumption)
    have hd : DifferentiableOn ℂ Complex.log slitPlane := fun _ h => (Complex.differentiableAt_log h).differentiableWithinAt
    have hl := (hd.analyticOnNhd Complex.isOpen_slitPlane _ (Complex.mem_slitPlane_iff.mpr (Or.inl (cay_right hz)))).comp hc
    have ht : AnalyticAt ℂ stripArg z := analyticAt_const.mul hl
    exact (ha _ (stripArg_mem hz)).comp ht
  · intro z hz
    have hi : cay (-z) = (cay z)⁻¹ := by simp [cay, inv_div, sub_eq_add_neg]
    have hs : stripArg (-z) = -stripArg z := by
      rw [stripArg, hi, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi
        (Complex.mem_slitPlane_iff.mpr (Or.inl (cay_right hz)))), mul_neg, stripArg]
    rw [hs]
    exact he _ (stripArg_mem hz)

noncomputable def foldRadicand (v : ℝ) (z : ℂ) := ((1+v)/2 : ℝ)/(1-z^2 : ℂ)
noncomputable def foldedCoord (v : ℝ) (z : ℂ) :=
  let k := (foldRadicand v z).sqrt
  (k-1)/(k+1)

private theorem fold_cut {z : ℂ} (hz : 0 < z.im) {v : ℝ} (hv : 1 ≤ v) :
    foldRadicand v z ∈ Complex.slitPlane := by
  have ha : 0 < (1+v)/2 := by linarith
  let den := 1-z^2
  have d_im : den.im = - (2*z.re*z.im) := by simp [den, sq, Complex.mul_im]; ring
  have d_re : den.re = 1-z.re^2+z.im^2 := by simp [den, sq, Complex.mul_re]; ring
  by_cases h : z.re=0
  · apply Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have dp : 0 < den.re := by rw [d_re,h]; positivity
    have dn : den ≠ 0 := by intro e; simp [e] at dp
    change 0 < ((((1+v)/2 : ℝ) : ℂ)/den).re
    simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos ha dp) (Complex.normSq_pos.mpr dn)
  · apply Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
    have di : den.im ≠ 0 := by rw [d_im]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) h) hz.ne')
    have dn : den ≠ 0 := by intro e; simp [e] at di
    change ((((1+v)/2 : ℝ) : ℂ)/den).im ≠ 0
    simp [Complex.div_im, ha.ne', di, Complex.normSq_pos.mpr dn |>.ne']

private theorem root_right {t : ℂ} (ht : t ∈ Complex.slitPlane) : 0 < t.sqrt.re := by
  have hp : 0 < ‖t‖+t.re := by
    rcases Complex.mem_slitPlane_iff.mp ht with h | h
    · linarith [norm_nonneg t]
    · linarith [(abs_lt.mp (Complex.abs_re_lt_norm.mpr h)).1]
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simpa using Real.sqrt_pos.mpr (half_pos hp)

private theorem right_to_disk {k : ℂ} (hk : 0 < k.re) : (k-1)/(k+1) ∈ ball 0 1 := by
  have dn : k+1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  simp only [mem_ball, dist_zero_right, norm_div, div_lt_one (norm_pos_iff.mpr dn)]
  have hx : Complex.normSq (k-1) < Complex.normSq (k+1) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hx
  nlinarith [norm_nonneg (k-1),norm_nonneg (k+1)]

theorem foldedCoord_disk {v : ℝ} (hv : 1 ≤ v) {z : ℂ} (hz : 0 < z.im) :
    foldedCoord v z ∈ ball 0 1 := right_to_disk (root_right (fold_cut hz hv))

theorem foldedCoord_analytic {v : ℝ} (hv : 1 ≤ v) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (foldedCoord v) z := by
  have hcut := fold_cut hz hv
  have hn : 1-z^2 ≠ 0 := by
    intro he
    simp [foldRadicand, he] at hcut
  have ha : AnalyticAt ℂ (foldRadicand v) z := by
    unfold foldRadicand
    fun_prop (disch := assumption)
  have hs := (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hcut).comp ha
  have hp := root_right hcut
  have dn : (foldRadicand v z).sqrt +1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  change AnalyticAt ℂ (fun t => ((foldRadicand v t).sqrt - 1)/((foldRadicand v t).sqrt + 1)) z
  have hs2 : AnalyticAt ℂ (fun t => (foldRadicand v t).sqrt) z := hs
  fun_prop (disch := assumption)

noncomputable def toHalf (b : ℝ) (z : ℂ) := (b : ℂ)*Complex.I*cay z

/-- Pullback of the actual bounded even strip function to the open disk. -/
theorem physical_disk_pullback {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip, g (-z)=g z) {M : ℝ} (hM : ∀ z ∈ unitStrip, ‖g z‖ ≤ M)
    {v b : ℝ} (hv : 1 ≤ v) (hb : 0 < b) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 1) ∧
      (∀ z ∈ ball 0 1, ‖G z‖ ≤ M) ∧
      ∀ z ∈ ball 0 1, ∀ d : ℂ, d^2=foldedCoord v (toHalf b z) → G z = g (stripArg d) := by
  obtain ⟨H,hH,hh⟩ := strip_disk_descent g ha he
  have hp (z : ℂ) (hz : z ∈ ball 0 1) : 0 < (toHalf b z).im := by
    simpa [toHalf, Complex.mul_im, Complex.mul_re] using mul_pos hb (cay_right hz)
  have hcoord (z : ℂ) (hz : z ∈ ball 0 1) := foldedCoord_disk hv (hp z hz)
  let G := fun z => H (foldedCoord v (toHalf b z))
  refine ⟨G, ?_, ?_, fun z hz d hd => hh _ (hcoord z hz) d hd⟩
  · intro z hz
    have h : ‖z‖ < 1 := by simpa using hz
    have hn : 1-z ≠ 0 := by intro e; simp [← sub_eq_zero.mp e] at h
    have ht : AnalyticAt ℂ (toHalf b) z := by unfold toHalf cay; fun_prop (disch := assumption)
    have hfold : AnalyticAt ℂ (foldedCoord v) (toHalf b z) := foldedCoord_analytic (z:=toHalf b z) hv (hp z hz)
    have hinner : AnalyticAt ℂ (foldedCoord v ∘ toHalf b) z := hfold.comp ht
    have hout : AnalyticAt ℂ H ((foldedCoord v ∘ toHalf b) z) := hH _ (hcoord z hz)
    change AnalyticAt ℂ (H ∘ (foldedCoord v ∘ toHalf b)) z
    exact hout.comp hinner
  · intro z hz
    let u := foldedCoord v (toHalf b z)
    have hr : u.sqrt^2=u := by rw [Complex.sqrt, ← Complex.cpow_mul_nat]; norm_num
    have hu : ‖u‖ < 1 := by simpa [u] using hcoord z hz
    have hw : ‖u.sqrt‖^2 < 1 := by rw [← norm_pow, hr]; exact hu
    have hd : u.sqrt ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball,dist_zero_right]
      nlinarith [norm_nonneg u.sqrt]
    change ‖H u‖ ≤ M
    rw [hh _ (hcoord z hz) _ hr]
    exact hM _ (stripArg_mem hd)

end ModularTwelve
