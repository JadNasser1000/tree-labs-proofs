import ShiftedMass
import HankelProjection

namespace ModularTwelve.Cut
open MeasureTheory Real Set Filter
open scoped FourierTransform Topology InnerProductSpace

private theorem plane_exp_integrable {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    {B k : ℝ} (hk : 0<k) (decay : ∀ z : ℂ,|g (‖z‖^2/2)|≤B*exp (-k*‖z‖)) :
    Integrable (spinPlane g) := by
  have tr := Complex.volume_preserving_equiv_real_prod.symm
  apply (tr.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mp
  have gc' : Continuous (spinPlane g) := Complex.continuous_ofReal.comp (gc.comp_continuous
    (f:=fun z : ℂ => ‖z‖^2/2) (by fun_prop) (fun z => show 0≤‖z‖^2/2 by positivity))
  have i := ((exp_abs_integrable (half_pos hk)).mul_prod (exp_abs_integrable (half_pos hk))).const_mul B
  apply i.mono' (gc'.aestronglyMeasurable.comp_measurable Complex.measurableEquivRealProd.symm.measurable)
  filter_upwards with p
  let z := Complex.measurableEquivRealProd.symm p
  have hp : |p.1|+|p.2| ≤2*‖z‖ := by
    change |z.re|+|z.im|≤2*‖z‖
    linarith only [Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]
  have B0 : 0≤B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (decay 0)) (exp_pos _)
  change ‖(g (‖z‖^2/2):ℂ)‖≤B*(exp (-(k/2)*|p.1|)*exp (-(k/2)*|p.2|))
  rw [Complex.norm_real,Real.norm_eq_abs,←exp_add]
  apply (decay z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) B0)
  nlinarith only [mul_le_mul_of_nonneg_left hp hk.le]

private theorem radial_scale {d : ℝ} (hd : 0<d) (z : ℂ) :
    √(3*(‖z‖^2/2)/d)=√(3/(2*d))*‖z‖ := by
  rw [show 3*(‖z‖^2/2)/d=3/(2*d)*‖z‖^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)]

theorem energy_hankel_cont {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0))
    (hi : Integrable (spinPlane h)) : ContinuousOn (spinTransform h) (Ici 0) := by
  have ct : Continuous (𝓕 (spinPlane h)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have ev : Continuous (fun E : ℝ => (𝓕 (spinPlane h) ((√(2*E):ℝ):ℂ)).re) :=
    Complex.continuous_re.comp (ct.comp (by fun_prop))
  apply ev.continuousOn.congr
  intro E hE
  dsimp only
  rw [spin_hankel_is_fourier hc hi]
  simp only [spinPlane,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    Real.sq_sqrt (show 0≤2*E by exact mul_nonneg (by norm_num) hE),mul_div_cancel_left₀ E (by norm_num : (2:ℝ)≠0)]

private theorem fourier_add_L1 {f g : ℂ → ℂ} (fi : Integrable f) (gi : Integrable g) :
    𝓕 (f+g)=𝓕 f+𝓕 g :=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂ fi gi


noncomputable def negativeProjection (h : ℝ → ℝ) (E : ℝ) := (h E-spinTransform h E)/2

theorem plane_integrable_of_tail {d : ℝ} (dp : 0<d) {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    (tail : SpinlessTail (d/24) g) : Integrable (spinPlane g) := by
  obtain ⟨M,_,dec⟩ := tail
  let k := (d*(2*π/3)+π)*√(3/(2*d))
  apply plane_exp_integrable gc (B:=M) (k:=k) (by dsimp [k]; positivity)
  intro z
  have t := dec (‖z‖^2/2) (by positivity)
  rw [show 24*(d/24)=d by ring,radial_scale dp] at t
  exact t.trans_eq (by dsimp [k]; ring_nf)

theorem negative_projection_tail {α : ℝ} {h : ℝ → ℝ} (hh : SpinlessTail α h) (ht : SpinlessTail α (spinTransform h)) :
    SpinlessTail α (negativeProjection h) := by
  obtain ⟨A,a,H⟩ := hh
  obtain ⟨B,b,K⟩ := ht
  refine ⟨(A+B)/2,by positivity,?_⟩
  intro E he
  unfold negativeProjection
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have N : |h E-spinTransform h E|≤|h E|+|spinTransform h E| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (h E) (-(spinTransform h E))
  linarith only [N,H E he,K E he]

theorem projected_trial_fourier {d : ℝ} (dp : 0<d) {h : ℝ → ℝ} (hc : Continuous h)
    (raw : SpinlessTail (d/24) h) (ret : SpinlessTail (d/24) (spinTransform h)) :
    ContinuousOn (negativeProjection h) (Ici 0) ∧
      ∀ T : ℝ,0≤T →spinTransform (negativeProjection h) T= -negativeProjection h T := by
  have iH := plane_integrable_of_tail dp hc.continuousOn raw
  have cR := energy_hankel_cont hc.continuousOn iH
  have cG : ContinuousOn (negativeProjection h) (Ici 0) := (hc.continuousOn.sub cR).div_const 2
  refine ⟨cG,?_⟩
  intro T hT
  let H := spinPlane h
  let G := spinPlane (negativeProjection h)
  have iG := plane_integrable_of_tail dp cG (negative_projection_tail raw ret)
  have eq (z : ℂ) : H z = G z+G z+𝓕 H z := by
    rw [spin_hankel_is_fourier hc.continuousOn iH]
    dsimp only [H,G,spinPlane,negativeProjection]; push_cast; ring
  have tI : Integrable (𝓕 H) := ((iH.sub iG).sub iG).congr (Filter.Eventually.of_forall
    (fun z => by change H z-G z-G z=_; linear_combination eq z))
  have split : H=G+G+𝓕 H := funext eq
  have E := congrArg (fun f : ℂ → ℂ => 𝓕 f) split
  rw [fourier_add_L1 (iG.add iG) tI,fourier_add_L1 iG iG] at E
  let z : ℂ := (√(2*T):ℝ)
  have en : ‖z‖^2/2=T := by
    dsimp [z]; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),Real.sq_sqrt (by positivity)]; ring
  have inv := iH.fourierInv_fourier_eq (f:=H) tI (v:=-z)
    (show ContinuousAt H (-z) from (Complex.continuous_ofReal.comp (hc.comp (by fun_prop))).continuousAt)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg] at inv
  have hv := congrFun E z
  change 𝓕 H z=𝓕 G z+𝓕 G z+𝓕 (𝓕 H) z at hv
  rw [inv,show H (-z)=H z by simp [H,spinPlane]] at hv
  have m : 𝓕 G z= -G z := by linear_combination -(eq z+hv)/2
  rw [spin_hankel_is_fourier cG iG] at m
  simpa only [G,spinPlane,en,←Complex.ofReal_neg,Complex.ofReal_inj] using m

end ModularTwelve.Cut
