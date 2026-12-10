import WitnessComplexSeed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace ModularTwelve
open MeasureTheory Real Set Filter
open scoped Topology

/-- Entire in the squared radial variable, including the origin and both sides of a root cut. -/
noncomputable def coshRoot (Z : ℂ) := ∑' n : ℕ,Z^n/((2*n).factorial:ℂ)

theorem cosh_root_square (z : ℂ) : coshRoot (z^2)=Complex.cosh z := by
  unfold coshRoot
  rw [Complex.cosh_eq_tsum]
  simp only [←pow_mul]

theorem cosh_root_entire : Differentiable ℂ coshRoot := by
  let F (n : ℕ) (z : ℂ) := z^n/((2*n).factorial:ℂ)
  have loc : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N,F n z) coshRoot atTop univ := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2
    intro K _ hc
    obtain ⟨R,bound⟩ := hc.bddAbove_image continuous_norm.continuousOn
    let r := max 1 R
    have rp : 0≤r := le_trans zero_le_one (le_max_left _ _)
    have sm := (Real.hasSum_cosh (√r)).summable
    apply tendstoUniformlyOn_tsum_nat sm
    intro n z hz
    change ‖z^n/((2*n).factorial:ℂ)‖≤_
    rw [norm_div,norm_pow,Complex.norm_natCast,pow_mul,Real.sq_sqrt rp]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((bound ⟨z,hz,rfl⟩).trans (le_max_right _ _)) n) (by positivity)
  apply differentiableOn_univ.mp (loc.differentiableOn _ isOpen_univ)
  exact Eventually.of_forall (fun _ => DifferentiableOn.fun_sum (fun i _ => by dsimp [F]; fun_prop))

noncomputable def shiftedRadialSeed (d y : ℝ) (z : ℂ) :=
  halfPlaneSeed d (coshRoot ((π:ℂ)^2*(z^2+(y:ℂ)^2)))

private theorem tube_root (z : ℂ) (y : ℝ) : ∃ w : ℂ, w^2=z^2+(y:ℂ)^2 ∧
    |w.im|≤|z.im| ∧ |z.re|+|y|≤2*(|w.re|+|z.im|) := by
  let Z := z^2+(y:ℂ)^2
  let w := Z^((2:ℂ)⁻¹)
  have sq : w^2=Z := Complex.cpow_nat_inv_pow Z (by norm_num)
  have re := congrArg Complex.re sq
  have im := congrArg Complex.im sq
  change (w^2).re=Z.re at re
  change (w^2).im=Z.im at im
  simp only [Z,pow_two,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at re
  simp only [Z,pow_two,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero] at im
  have uv : w.re*w.im=z.re*z.im := by linarith only [im,mul_comm w.im w.re,mul_comm z.im z.re]
  have ord : w.im^2≤z.im^2 := by
    by_contra! h
    have non : 0<w.im^2+z.re^2 := by linarith only [sq_nonneg z.im,sq_nonneg z.re,h]
    have b := mul_pos (sub_pos.mpr h) non
    nlinarith only [b,congrArg (fun t : ℝ => t^2) uv,mul_nonneg (sq_nonneg y) (sq_nonneg w.im),congrArg (fun t : ℝ => t*w.im^2) re]
  have major : z.re^2+y^2≤(|w.re|+|z.im|)^2 := by
    nlinarith only [re,sq_abs w.re,sq_abs z.im,sq_nonneg w.im,mul_nonneg (abs_nonneg w.re) (abs_nonneg z.im)]
  have rx : |z.re|≤|w.re|+|z.im| := le_of_sq_le_sq (by nlinarith only [major,sq_abs z.re,sq_nonneg y]) (by positivity)
  have ry : |y|≤|w.re|+|z.im| := le_of_sq_le_sq (by nlinarith only [major,sq_abs y,sq_nonneg z.re]) (by positivity)
  exact ⟨w,sq,le_of_sq_le_sq (by simpa only [sq_abs] using ord) (abs_nonneg _),by linarith only [rx,ry]⟩

private theorem tube_id {z w : ℂ} {y : ℝ} (sq : w^2=z^2+(y:ℂ)^2) :
    coshRoot ((π:ℂ)^2*(z^2+(y:ℂ)^2))=Complex.cosh ((π:ℂ)*w) := by
  rw [←sq,←mul_pow,cosh_root_square]

theorem shifted_radial_holomorphic {d : ℝ} (hd : 39≤d) (y : ℝ) :
    DifferentiableOn ℂ (shiftedRadialSeed d y) {z : ℂ | |z.im|<1/2} := by
  apply (half_plane_seed_holomorphic hd).comp (cosh_root_entire.differentiableOn.comp (by fun_prop) (mapsTo_univ _ _))
  intro z hz
  obtain ⟨w,sq,wi,_⟩ := tube_root z y
  change 0<(coshRoot ((π:ℂ)^2*(z^2+(y:ℂ)^2))).re
  rw [tube_id sq]
  have pos := abs_lt.mp (wi.trans_lt (show |z.im|<1/2 from hz))
  have eq : (Complex.cosh ((π:ℂ)*w)).re=cosh (π*w.re)*cos (π*w.im) := by
    rw [show (π:ℂ)*w=((π*w.re:ℝ):ℂ)+((π*w.im:ℝ):ℂ)*Complex.I by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]]
    rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,←Complex.ofReal_cosh,←Complex.ofReal_sinh,←Complex.ofReal_sin,←Complex.ofReal_cos]
    simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero]
  rw [eq]
  exact mul_pos (cosh_pos _) (cos_pos_of_mem_Ioo ⟨by nlinarith only [mul_lt_mul_of_pos_left pos.1 pi_pos],by nlinarith only [mul_lt_mul_of_pos_left pos.2 pi_pos]⟩)

theorem shifted_radial_bound {d : ℝ} (hd : 39≤d) (y : ℝ) {z : ℂ} (hz : |z.im|≤1/2) :
    ‖shiftedRadialSeed d y z‖≤4*exp (π/2)*exp (-(π/2)*|z.re|)*exp (-(π/2)*|y|) := by
  obtain ⟨w,sq,wi,geo⟩ := tube_root z y
  unfold shiftedRadialSeed
  rw [tube_id sq]
  have b := strip_seed_decay hd (wi.trans hz)
  apply b.trans
  rw [mul_assoc (4*_),←Real.exp_add,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left geo pi_pos.le,mul_le_mul_of_nonneg_left hz pi_pos.le]

theorem shifted_radial_real {d : ℝ} (hd : 39≤d) (x y : ℝ) :
    shiftedRadialSeed d y (x:ℂ)=(unprojectedSeed d (√(x^2+y^2)):ℂ) := by
  have sq : (((√(x^2+y^2):ℝ):ℂ))^2=(x:ℂ)^2+(y:ℂ)^2 := by exact_mod_cast Real.sq_sqrt (show 0≤x^2+y^2 by positivity)
  unfold shiftedRadialSeed
  rw [tube_id sq,←Complex.ofReal_mul,←Complex.ofReal_cosh,half_plane_seed_real hd]
end ModularTwelve

