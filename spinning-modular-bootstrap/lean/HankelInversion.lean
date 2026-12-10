import WitnessFourier
import Mathlib.Analysis.Fourier.Inversion

namespace ModularTwelve
open MeasureTheory Real Set
open scoped FourierTransform InnerProductSpace

noncomputable def spinPlane (g : ℝ → ℝ) (z : ℂ) : ℂ := g (‖z‖^2/2)

private theorem spin_plane_cont {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0)) :
    Continuous (spinPlane g) := Complex.continuous_ofReal.comp (gc.comp_continuous
      (f:=fun z : ℂ => ‖z‖^2/2) (by fun_prop) (fun z => show 0≤‖z‖^2/2 by positivity))

private theorem dot (z w : ℂ) : ⟪z,w⟫_ℝ=z.re*w.re+z.im*w.im := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  change (w*(starRingEnd ℂ) z).re=_
  simp [Complex.mul_re]; ring

/-- The radial energy integral is the actual Euclidean Fourier transform at every frequency. -/
theorem spin_hankel_is_fourier {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    (gi : Integrable (spinPlane g)) (w : ℂ) :
    𝓕 (spinPlane g) w = spinPlane (spinTransform g) w := by
  let phase := fun z : ℂ => -2*π*⟪z,w⟫_ℝ
  let H := fun z : ℂ => Complex.exp ((phase z:ℂ)*Complex.I)*spinPlane g z
  have C := spin_plane_cont gc
  have hc : Continuous H := by dsimp [H,phase]; fun_prop
  have hi : Integrable H := gi.norm.mono' hc.aestronglyMeasurable (by
    filter_upwards with z
    simp [H,Complex.norm_exp])
  rw [Real.fourier_eq']
  change (∫ z,H z)=_
  apply Complex.ext
  · have eq := (integral_re hi).symm
    change (∫ z,H z).re=∫ z,(H z).re at eq
    rw [eq]
    let F := fun p : ℝ × ℝ => g ((p.1^2+p.2^2)/2)*cos ((2*π*w.re)*p.1+(2*π*w.im)*p.2)
    have idF (p : ℝ × ℝ) : (H (Complex.measurableEquivRealProd.symm p)).re=F p := by
      let z := Complex.measurableEquivRealProd.symm p
      have n : ‖z‖^2=p.1^2+p.2^2 := by
        rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp only [pow_two]; rfl
      change (H z).re=_
      simp only [H,spinPlane,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
        Complex.exp_ofReal_mul_I_re,n,phase,dot]
      change cos (-2*π*(p.1*w.re+p.2*w.im))*g ((p.1^2+p.2^2)/2)=_
      rw [show -2*π*(p.1*w.re+p.2*w.im) = -((2*π*w.re)*p.1+(2*π*w.im)*p.2) by ring,cos_neg]
      dsimp only [F]; ring
    have tr := Complex.volume_preserving_equiv_real_prod.symm
    have mc := Complex.measurableEquivRealProd.symm.measurableEmbedding
    rw [←tr.integral_comp mc (fun z => (H z).re)]
    simp_rw [idF]
    have fc : Continuous F := by
      have base := gc.comp_continuous (f:=fun p : ℝ × ℝ => (p.1^2+p.2^2)/2) (by fun_prop)
        (fun p => show 0≤(p.1^2+p.2^2)/2 by positivity)
      exact base.mul (by fun_prop)
    have fi : Integrable F := by
      have i := (tr.integrable_comp_emb mc).2 hi.re
      exact i.congr (Filter.Eventually.of_forall idF)
    let T := ‖w‖^2/2
    let G := fun E => g E*spinJ (4*π*√(E*T))
    have mean (r : ℝ) (hr : 0<r) :
        (∫ θ in (0:ℝ)..2*π,F (r*cos θ,r*sin θ))=2*π*G ((1/2)*r^2) := by
      have en (θ : ℝ) : ((r*cos θ)^2+(r*sin θ)^2)/2=r^2/2 := by
        rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
      have wn : ‖w‖^2=w.re^2+w.im^2 := by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp only [pow_two]
      have arg : √(((2*π*w.re)*r)^2+((2*π*w.im)*r)^2)=4*π*√((1/2*r^2)*T) := by
        have eq : ((2*π*w.re)*r)^2+((2*π*w.im)*r)^2=(4*π*√((1/2*r^2)*T))^2 := by
          dsimp [T]; rw [mul_pow (4*π),Real.sq_sqrt (by positivity),wn]; ring
        rw [eq,Real.sqrt_sq (by dsimp [T]; positivity)]
      simp only [F,en,←mul_assoc (2*π*w.re),←mul_assoc (2*π*w.im)]
      rw [intervalIntegral.integral_const_mul,spin_cosine_rotation,arg]
      dsimp [G]; ring_nf
    have P := plane_to_energy (α:=1/2) (by norm_num) F fc fi G mean
    simpa only [spinPlane,Complex.ofReal_re,spinTransform,show π/(1/2)=2*π by ring] using P
  · have eq := (integral_im hi).symm
    change (∫ z,H z).im=∫ z,(H z).im at eq
    rw [eq]
    have odd (z : ℂ) : (H (-z)).im= -(H z).im := by
      simp only [H,phase,inner_neg_left,spinPlane,norm_neg,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_add,Complex.exp_ofReal_mul_I_im]
      rw [mul_neg,sin_neg,neg_mul]
    have Z := integral_neg_eq_self (fun z : ℂ => (H z).im) volume
    simp only [odd,integral_neg] at Z
    change _=0
    linarith only [Z]

/-- Fourier inversion for the actual energy Hankel operator, on continuous L¹ radial data
whose Hankel transform is integrable on the plane. -/
theorem spin_hankel_inversion {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    (gi : Integrable (spinPlane g)) (hc : ContinuousOn (spinTransform g) (Ici 0))
    (hi : Integrable (spinPlane (spinTransform g))) {T : ℝ} (ht : 0≤T) :
    spinTransform (spinTransform g) T=g T := by
  have eq : 𝓕 (spinPlane g)=spinPlane (spinTransform g) := funext (spin_hankel_is_fourier gc gi)
  let w : ℂ := (√(2*T):ℝ)
  have en : ‖w‖^2/2=T := by
    dsimp [w]; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]; ring
  have inv := congrFun ((spin_plane_cont gc).fourierInv_fourier_eq gi (eq ▸ hi)) (-w)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,eq,spin_hankel_is_fourier hc hi] at inv
  simpa only [spinPlane,norm_neg,en,Complex.ofReal_inj] using inv

end ModularTwelve
