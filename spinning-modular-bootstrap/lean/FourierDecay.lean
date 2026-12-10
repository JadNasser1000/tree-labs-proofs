import RealDifference
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

namespace ModularTwelve
open Real Filter Set MeasureTheory
open scoped Topology Real FourierTransform

private abbrev Plane := ℝ × ℝ

private noncomputable def frequency (a b : ℝ) (p : Plane) : StrongDual ℝ Plane :=
  (a*p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b*p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem frequency_apply (a b : ℝ) (p t : Plane) :
    frequency a b p t = a*p.1*t.1+b*p.2*t.2 := rfl

private noncomputable def frequencyEquiv (a b : ℝ) (ha : a≠0) (hb : b≠0) :
    Plane ≃ₗ[ℝ] StrongDual ℝ Plane where
  toFun := frequency a b
  invFun := fun L => (L (1,0)/a,L (0,1)/b)
  left_inv p := by simp [frequency_apply,ha,hb]
  right_inv L := by
    apply ContinuousLinearMap.ext
    intro t
    change a*(L (1,0)/a)*t.1+b*(L (0,1)/b)*t.2=L t
    have e : t=t.1 • ((1,0):Plane)+t.2 • ((0,1):Plane) := by ext <;> simp
    have h := congrArg L e
    simp only [map_add,map_smul,smul_eq_mul] at h
    rw [show a*(L (1,0)/a)=L (1,0) by field_simp,show b*(L (0,1)/b)=L (0,1) by field_simp]
    linarith only [h, mul_comm (L (1,0)) t.1,mul_comm (L (0,1)) t.2]
  map_add' x y := by apply ContinuousLinearMap.ext; intro t; change a*(x.1+y.1)*t.1+b*(x.2+y.2)*t.2=_; simp only [add_apply,frequency_apply]; ring
  map_smul' r x := by apply ContinuousLinearMap.ext; intro t; change a*(r*x.1)*t.1+b*(r*x.2)*t.2=_; simp only [RingHom.id_apply,smul_apply,smul_eq_mul,frequency_apply]; ring

private noncomputable def phase (a b : ℝ) (f : Plane → ℝ) (p t : Plane) :=
  Complex.exp (((a*p.1*t.1+b*p.2*t.2:ℝ):ℂ)*Complex.I)*(f t:ℂ)

private theorem phase_decay {a b : ℝ} (ha : a≠0) (hb : b≠0) (f : Plane → ℝ) :
    Tendsto (fun p => ∫ t, phase a b f p t ∂quadrantVolume) (cocompact _) (𝓝 0) := by
  let Q := Ici (0:ℝ) ×ˢ Ici (0:ℝ)
  have qm : MeasurableSet Q := measurableSet_Ici.prod measurableSet_Ici
  let g := Q.indicator (fun t => (f t:ℂ))
  let a' := -a/(2*π)
  let b' := -b/(2*π)
  have a0 : a'≠0 := div_ne_zero (neg_ne_zero.mpr ha) (by positivity)
  have b0 : b'≠0 := div_ne_zero (neg_ne_zero.mpr hb) (by positivity)
  let E := (frequencyEquiv a' b' a0 b0).toContinuousLinearEquiv
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have h := (_root_.tendsto_integral_exp_smul_cocompact g volume).comp E.toHomeomorph.toCocompactMap.cocompact_tendsto'
  apply h.congr
  intro p
  change (∫ t, 𝐞 (-(frequency a' b' p t)) • g t)=_
  rw [show quadrantVolume=volume.restrict Q by exact Measure.prod_restrict _ _,←integral_indicator qm]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t∈Q
  · simp only [g,Set.indicator_of_mem ht,Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,phase]
    have e : 2*π*(-frequency a' b' p t)=a*p.1*t.1+b*p.2*t.2 := by
      rw [frequency_apply]
      dsimp [a',b']; field_simp; ring
    rw [e]
  · simp [ht,g]

private theorem phase_int {A ε : ℝ} (hA : 0≤A) (hε : 0≤ε) {f : Plane → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p => |f p| * exp ((A+ε)*(p.1+p.2))) quadrantVolume) (a b : ℝ) (x : Plane) :
    Integrable (phase a b f x) quadrantVolume := by
  apply hi.mono' (by apply Measurable.aestronglyMeasurable; unfold phase; fun_prop)
  filter_upwards [quadrant_ae_nonneg] with p hp
  simp only [phase,norm_mul,Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero,
    one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg (add_nonneg hA hε) (add_nonneg hp.1 hp.2)))

/-- The real Fourier eigencondition forces decay along every escape in the full plane. -/
theorem cosine_eigen_decay {A ε : ℝ} (hA : 0<A) (hε : 0≤ε) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p => |f p| * exp ((A+ε)*(p.1+p.2))) quadrantVolume)
    (eig : ∀ p : ℝ × ℝ,fourierContinuation A f ((p.1:ℂ),(p.2:ℂ))=(f p:ℂ)) :
    Tendsto f (cocompact _) (𝓝 0) := by
  let M := fun a b (x : Plane) => ∫ t,phase a b f x t ∂quadrantVolume
  have d (a b : ℝ) (ha : a≠0) (hb : b≠0) : Tendsto (M a b) (cocompact _) (𝓝 0) := phase_decay ha hb f
  have z := hA.ne'
  have n := neg_ne_zero.mpr z
  have t := (((d A A z z).add (d A (-A) z n)).add (d (-A) A n z)).add (d (-A) (-A) n n)
  let c : ℂ := -((2*A/π:ℝ):ℂ)/4
  have lim : Tendsto (fun p => c*(M A A p+M A (-A) p+M (-A) A p+M (-A) (-A) p)) (cocompact _) (𝓝 0) := by
    simpa only [add_zero,mul_zero] using t.const_mul c
  have eq (p : Plane) : c*(M A A p+M A (-A) p+M (-A) A p+M (-A) (-A) p)=(f p:ℂ) := by
    let I := fun a b => phase a b f p
    have ii (a b : ℝ) : Integrable (I a b) quadrantVolume := phase_int hA.le hε hf hi a b p
    have su : Integrable (fun t => I A A t+I A (-A) t) quadrantVolume := (ii _ _).add (ii _ _)
    have sv : Integrable (fun t => I A A t+I A (-A) t+I (-A) A t) quadrantVolume := su.add (ii _ _)
    have e : (∫ t,realCosIntegrand A f p t ∂quadrantVolume) =
        (M A A p+M A (-A) p+M (-A) A p+M (-A) (-A) p)/4 := by
      change _ = ((∫ t,I A A t ∂quadrantVolume)+(∫ t,I A (-A) t ∂quadrantVolume)+
        (∫ t,I (-A) A t ∂quadrantVolume)+(∫ t,I (-A) (-A) t ∂quadrantVolume))/4
      rw [←integral_add (ii _ _) (ii _ _),←integral_add su (ii _ _),←integral_add sv (ii _ _),←integral_div]
      apply integral_congr_ae
      filter_upwards with t
      dsimp [realCosIntegrand,I,phase,Complex.cos]
      push_cast
      simp only [add_mul,Complex.exp_add]
      ring_nf
    rw [←eig p]
    change c*_ = -((2*A/π:ℝ):ℂ)*(∫ t,realCosIntegrand A f p t ∂quadrantVolume)
    rw [e]
    dsimp [c]; ring
  simpa only [Complex.zero_re,Function.comp_def,eq,Complex.ofReal_re] using
    (Complex.continuous_re.continuousAt.tendsto.comp lim)

end ModularTwelve
