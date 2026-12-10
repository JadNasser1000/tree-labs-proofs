import Fold
import Tangent

namespace ModularTwelve
open Real Set MeasureTheory Filter
open scoped Topology

noncomputable def rootCos (R : ℝ) (z : ℂ) := Complex.cos ((R:ℂ)*z.sqrt)
noncomputable def factoredCos (α t : ℝ) (z : ℂ) :=
  let R := 4*π*α*t
  Complex.cos ((R:ℂ)*z)-rootCos R (z^2+(1/α:ℝ))

private theorem root_square (z : ℂ) : z.sqrt^2=z := by
  rw [Complex.sqrt,←Complex.cpow_mul_nat]; norm_num

theorem rootCos_square (R : ℝ) (w : ℂ) : rootCos R (w^2)=Complex.cos ((R:ℂ)*w) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (root_square (w^2)) with h|h <;> simp [rootCos,h]

theorem rootCos_analytic (R : ℝ) (z : ℂ) : AnalyticAt ℂ (rootCos R) z := by
  have diff : DifferentiableOn ℂ (rootCos R) univ := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (univ_mem : univ∈𝓝 (0:ℂ))).mp
    constructor
    · intro x hx
      have xnz : x≠0 := hx.2
      rcases Complex.mem_slitPlane_or_neg_mem_slitPlane xnz with a|b
      · exact (Complex.differentiableAt_cos.comp x ((Complex.differentiableAt_sqrt a).const_mul (R:ℂ))).differentiableWithinAt
      · let k := fun v : ℂ => Complex.I*(-v).sqrt
        have eqk (v : ℂ) : (k v)^2=v := by simp [k,mul_pow,Complex.I_sq,root_square]
        have hd : DifferentiableAt ℂ k x := ((Complex.differentiableAt_sqrt b).comp x differentiableAt_id.neg).const_mul _
        have eq (v : ℂ) : rootCos R v=Complex.cos ((R:ℂ)*k v) := (congrArg (rootCos R) (eqk v).symm).trans (rootCos_square R (k v))
        exact (Complex.differentiableAt_cos.comp x (hd.const_mul (R:ℂ))).differentiableWithinAt.congr
          (fun v _ => eq v) (eq x)
    · exact Complex.continuous_cos.continuousAt.comp
        (continuousAt_const.mul (Complex.continuousAt_sqrt (Or.inl (by simp))))
  exact diff.analyticOnNhd isOpen_univ z (mem_univ _)

theorem cosine_norm_bound (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  unfold Complex.cos
  rw [norm_div,Real.cosh_eq]
  have h := norm_add_le (Complex.exp (z*Complex.I)) (Complex.exp (-z*Complex.I))
  simp [Complex.norm_exp] at h
  simpa [add_comm] using div_le_div_of_nonneg_right h (show (0:ℝ)≤2 by norm_num)

theorem shifted_root_strip {z : ℂ} {v : ℝ} (hv : 0≤v) : |(z^2+(v:ℂ)).sqrt.im| ≤ |z.im| := by
  let w := (z^2+(v:ℂ)).sqrt
  have e : w^2=z^2+(v:ℂ) := root_square _
  have re := congrArg Complex.re e
  have im := congrArg Complex.im e
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,add_zero] at re im
  change |w.im| ≤ |z.im|
  apply le_of_sq_le_sq _ (abs_nonneg _)
  simp only [sq_abs]
  by_contra! H
  have h1 : z.re^2<w.re^2 := by nlinarith only [re,H,hv]
  have h2 : w.re*w.im=z.re*z.im := by linarith only [im]
  have h3 := mul_lt_mul_of_pos_right h1 (show 0<w.im^2 by linarith [sq_nonneg z.im])
  have h4 := mul_le_mul_of_nonneg_left H.le (sq_nonneg z.re)
  nlinarith only [h3,h4,congrArg (fun a : ℝ => a^2) h2]

private theorem sin_bound {w : ℂ} {R : ℝ} (hr : 0≤R) (hw : |w.im|≤1) :
    ‖Complex.sin ((R:ℂ)*w)‖ ≤ ‖w‖*sinh R := by
  have der (t : ℝ) : HasDerivAt (fun u : ℝ => Complex.sin ((u:ℂ)*w))
      (Complex.cos ((t:ℂ)*w)*w) t := by
    simpa using ((Complex.hasDerivAt_sin _).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).mul_const w)).comp_ofReal
  have cont : Continuous (fun t : ℝ => Complex.cos ((t:ℂ)*w)*w) := by fun_prop
  have sint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) (cont.intervalIntegrable 0 R)
  simp only [Complex.ofReal_zero,zero_mul,Complex.sin_zero,sub_zero] at sint
  have h (t : ℝ) (ht : t∈Icc 0 R) : ‖Complex.cos ((t:ℂ)*w)*w‖ ≤ cosh t*‖w‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (cosine_norm_bound _).trans (cosh_le_cosh.2 _)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right ht.1 hw
  rw [←sint]
  apply (intervalIntegral.norm_integral_le_integral_norm hr).trans
  have K := intervalIntegral.integral_mono_on (μ:=volume) hr (cont.norm.intervalIntegrable 0 R)
    ((Real.continuous_cosh.mul continuous_const).intervalIntegrable 0 R) h
  simp only [Pi.mul_apply] at K
  rw [intervalIntegral.integral_mul_const] at K
  have ci := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sinh t)
    (Real.continuous_cosh.intervalIntegrable 0 R)
  simpa [ci,mul_comm] using K

private theorem root_deriv_at_sq {R : ℝ} (hr : 0≤R) {w : ℂ} (hw : |w.im|≤1) (hn : w≠0) :
    ‖deriv (rootCos R) (w^2)‖ ≤ R*sinh R/2 := by
  have d := ((rootCos_analytic R (w^2)).differentiableAt.hasDerivAt.comp w (hasDerivAt_pow 2 w))
  have g := (Complex.hasDerivAt_cos ((R:ℂ)*w)).comp w ((hasDerivAt_id w).const_mul (R:ℂ))
  have eq : (rootCos R) ∘ (fun x : ℂ => x^2) = (fun x : ℂ => Complex.cos ((R:ℂ)*x)) := funext (rootCos_square R)
  rw [eq] at d
  have e := congrArg (fun z : ℂ => ‖z‖) (d.unique g)
  simp only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,norm_mul,Complex.norm_two,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hr,mul_one] at e
  have b := mul_le_mul_of_nonneg_right (sin_bound hr hw) hr
  apply (le_of_mul_le_mul_right (a:=‖w‖) _ (norm_pos_iff.mpr hn))
  nlinarith only [e,b]

theorem factoredCos_step {R u : ℝ} {z : ℂ} (hr : 0≤R) (hu : 0≤u) (hz : |z.im|≤1) :
    ‖Complex.cos ((R:ℂ)*z)-rootCos R (z^2+(u:ℂ))‖ ≤ (R*sinh R/2)*u := by
  let g := fun v : ℝ => rootCos R (z^2+(v:ℂ))
  let d := fun v : ℝ => deriv (rootCos R) (z^2+(v:ℂ))
  have der (v : ℝ) : HasDerivAt g (d v) v := by
    dsimp [g,d]
    simpa only [Function.comp_def,id_eq,mul_one] using (((rootCos_analytic R _).differentiableAt.hasDerivAt.comp (v:ℂ)
      ((hasDerivAt_id (v:ℂ)).const_add (z^2))).comp_ofReal)
  have zero : ‖deriv (rootCos R) 0‖ ≤ R*sinh R/2 := by
    have hc : Continuous (deriv (rootCos R)) := continuous_iff_continuousAt.mpr (fun x => (rootCos_analytic R x).deriv.continuousAt)
    have hp : Continuous (fun t : ℝ => (t:ℂ)^2) := by fun_prop
    have c : ContinuousAt (fun t : ℝ => ‖deriv (rootCos R) ((t:ℂ)^2)‖) 0 := (hc.comp hp).norm.continuousAt
    apply le_of_tendsto ((show Tendsto (fun t : ℝ => ‖deriv (rootCos R) ((t:ℂ)^2)‖)
      (𝓝[>] 0) (𝓝 ‖deriv (rootCos R) 0‖) by simpa using c.tendsto.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    exact root_deriv_at_sq hr (by simp) (Complex.ofReal_ne_zero.mpr ht.ne')
  have bound (v : ℝ) (hv : v∈Ico 0 u) : ‖d v‖≤R*sinh R/2 := by
    let w := (z^2+(v:ℂ)).sqrt
    have eq : w^2=z^2+(v:ℂ) := root_square _
    change ‖deriv (rootCos R) (z^2+(v:ℂ))‖≤_
    rw [←eq]
    by_cases h : w=0
    · simpa [h] using zero
    · exact root_deriv_at_sq hr ((shifted_root_strip hv.1).trans hz) h
  have ans := norm_image_sub_le_of_norm_deriv_le_segment' (fun v _ => (der v).hasDerivWithinAt) bound u ⟨hu,le_rfl⟩
  simpa [g,rootCos_square,norm_sub_rev] using ans

end ModularTwelve
