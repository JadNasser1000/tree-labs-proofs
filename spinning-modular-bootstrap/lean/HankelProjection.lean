import HankelTail

namespace ModularTwelve
open Real Set MeasureTheory
open scoped FourierTransform InnerProductSpace

/-- Contour decay puts the genuine Fourier transform of the seed in unweighted L¹. -/
theorem transform_seed_integrable {d : ℝ} (hd : 39≤d) :
    Integrable (𝓕 (spinPlane (spinSeed d))) := by
  obtain ⟨ct,hi⟩ := spin_seed_L1 hd
  let F := 𝓕 (spinPlane (spinSeed d))
  let B := (2*d/3)*transformTailConstant
  let k := (2*π*d/3)*√(3/(2*d))
  have dp : 0<d := by linarith
  have kp : 0<k := by dsimp [k]; positivity
  have B0 : 0≤B := by dsimp [B,transformTailConstant]; positivity
  have dec (z : ℂ) : ‖F z‖≤B*exp (-k*‖z‖) := by
    let x := √(3/(2*d))*‖z‖
    have x0 : 0≤x := by dsimp [x]; positivity
    have eq : d*x^2/3=‖z‖^2/2 := by
      dsimp [x]; rw [mul_pow,Real.sq_sqrt (by positivity)]; field_simp
    have h := seed_hankel_critical_decay hd x0
    rw [eq] at h
    dsimp only [F]; rw [spin_hankel_is_fourier ct.continuousOn hi,spinPlane,Complex.norm_real,Real.norm_eq_abs]
    apply h.trans_eq
    dsimp only [B,k,x]; ring_nf
  have fc : Continuous F := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  let tr := Complex.volume_preserving_equiv_real_prod.symm
  apply (tr.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mp
  apply (((exp_abs_integrable (half_pos kp)).mul_prod (exp_abs_integrable (half_pos kp))).const_mul B).mono'
    (fc.aestronglyMeasurable.comp_measurable Complex.measurableEquivRealProd.symm.measurable)
  filter_upwards with p
  let z := Complex.measurableEquivRealProd.symm p
  have sz : |p.1|+|p.2|≤2*‖z‖ := by
    change |z.re|+|z.im|≤2*‖z‖
    linarith only [Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]
  change ‖F z‖≤B*(exp (-(k/2)*|p.1|)*exp (-(k/2)*|p.2|))
  rw [←exp_add]
  apply (dec z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) B0)
  nlinarith only [mul_le_mul_of_nonneg_left sz kp.le]

/-- The explicit projected witness has Hankel eigenvalue minus one for all physical
energies, before imposing any sign or Cardy-tail estimates on that projection. -/
theorem prescribed_projection_eigenvalue {d : ℝ} (hd : 39≤d) {T : ℝ} (hT : 0≤T) :
    spinTransform (projectedSeed d) T= -projectedSeed d T := by
  let H := spinPlane (spinSeed d)
  let G := spinPlane (projectedSeed d)
  obtain ⟨cH,iH⟩ := spin_seed_L1 hd
  have cG := projected_seed_continuous hd
  have tI := transform_seed_integrable hd
  have eq (z : ℂ) : H z = G z+G z+𝓕 H z := by
    rw [spin_hankel_is_fourier cH.continuousOn iH]
    dsimp only [H,G,spinPlane,projectedSeed]; push_cast; ring
  have iG : Integrable G := ((iH.sub tI).const_mul (1/2:ℂ)).congr
    (ae_of_all _ fun z => by change 1/2*(H z-𝓕 H z)=G z; linear_combination (eq z)/2)
  have add {f g : ℂ → ℂ} (fi : Integrable f) (gi : Integrable g) : 𝓕 (f+g)=𝓕 f+𝓕 g :=
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂ fi gi
  have split : H=G+G+𝓕 H := funext eq
  have E := congrArg (fun f : ℂ → ℂ => 𝓕 f) split
  rw [add (iG.add iG) tI,add iG iG] at E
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
