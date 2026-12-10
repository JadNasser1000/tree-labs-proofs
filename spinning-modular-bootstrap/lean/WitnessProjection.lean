import HankelInversion
import WitnessSeed

namespace ModularTwelve
open MeasureTheory Real Set Filter
open scoped FourierTransform Topology InnerProductSpace

/-- The actual real input and its negative Fourier projection in source energy coordinates. -/
noncomputable def spinSeed (d E : ℝ) := unprojectedSeed d (√(3*E/d))
noncomputable def projectedSeed (d E : ℝ) := (spinSeed d E-spinTransform (spinSeed d) E)/2
noncomputable def seedThreshold (d : ℝ) := d*(spinSite d 0)^2/3+1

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

theorem spin_seed_L1 {d : ℝ} (hd : 39≤d) :
    Continuous (spinSeed d) ∧ Integrable (spinPlane (spinSeed d)) := by
  have dp : 0<d := by linarith
  have ct : Continuous (spinSeed d) := (unprojected_seed_continuous hd).comp (by fun_prop)
  refine ⟨ct,plane_exp_integrable ct.continuousOn (B:=4) (k:=π*√(3/(2*d))) (by positivity) ?_⟩
  intro z
  have H := unprojected_seed_envelope hd (√(3*(‖z‖^2/2)/d))
  dsimp only [spinSeed]; rw [radial_scale dp] at H ⊢
  convert H using 2; ring_nf

private theorem energy_hankel_cont {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0))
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

theorem projected_seed_continuous {d : ℝ} (hd : 39≤d) : ContinuousOn (projectedSeed d) (Ici 0) :=
  ((spin_seed_L1 hd).1.continuousOn.sub (energy_hankel_cont (spin_seed_L1 hd).1.continuousOn
    (spin_seed_L1 hd).2)).div_const 2

private theorem fourier_add_L1 {f g : ℂ → ℂ} (fi : Integrable f) (gi : Integrable g) :
    𝓕 (f+g)=𝓕 f+𝓕 g :=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂ fi gi

/-- The negative eigenvalue follows from genuine Fourier inversion for the constructed
projection once its source envelope holds. -/
theorem projected_seed_fourier_minus {d : ℝ} (hd : 39≤d) (tail : SpinlessTail (d/24) (projectedSeed d))
    {T : ℝ} (hT : 0≤T) : spinTransform (projectedSeed d) T= -projectedSeed d T := by
  let H := spinPlane (spinSeed d)
  let G := spinPlane (projectedSeed d)
  have dp : 0<d := by linarith
  obtain ⟨cH,iH⟩ := spin_seed_L1 hd
  have cG := projected_seed_continuous hd
  have iG : Integrable G := by
    obtain ⟨M,hM,dec⟩ := tail
    let k := (d*(2*π/3)+π)*√(3/(2*d))
    apply plane_exp_integrable cG (B:=M) (k:=k) (by dsimp [k]; positivity)
    intro z
    have t := dec (‖z‖^2/2) (by positivity)
    rw [show 24*(d/24)=d by ring,radial_scale dp] at t
    exact t.trans_eq (by dsimp [k]; ring_nf)
  have eq (z : ℂ) : H z = G z+G z+𝓕 H z := by
    rw [spin_hankel_is_fourier cH.continuousOn iH]
    dsimp only [H,G,spinPlane,projectedSeed]; push_cast; ring
  have tI : Integrable (𝓕 H) := ((iH.sub iG).sub iG).congr (Filter.Eventually.of_forall
    (fun z => by change H z-G z-G z=_; linear_combination eq z))
  have split : H=G+G+𝓕 H := funext eq
  have E := congrArg (fun f : ℂ → ℂ => 𝓕 f) split
  rw [fourier_add_L1 (iG.add iG) tI,fourier_add_L1 iG iG] at E
  let z : ℂ := (√(2*T):ℝ)
  have en : ‖z‖^2/2=T := by
    dsimp [z]; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),Real.sq_sqrt (by positivity)]; ring
  have inv := iH.fourierInv_fourier_eq (f:=H) tI (v:=-z)
    (show ContinuousAt H (-z) from (Complex.continuous_ofReal.comp (cH.comp (by fun_prop))).continuousAt)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg] at inv
  have hv := congrFun E z
  change 𝓕 H z=𝓕 G z+𝓕 G z+𝓕 (𝓕 H) z at hv
  rw [inv,show H (-z)=H z by simp [H,spinPlane]] at hv
  have m : 𝓕 G z= -G z := by linear_combination -(eq z+hv)/2
  rw [spin_hankel_is_fourier cG iG] at m
  simpa only [G,spinPlane,en,←Complex.ofReal_neg,Complex.ofReal_inj] using m

end ModularTwelve
