import KernelBound
import VacuumMass

namespace ModularTwelve
open Real Set MeasureTheory Filter
open scoped Topology

noncomputable def factoredIntegrand (α : ℝ) (f : ℝ × ℝ → ℝ) (z : ℂ × ℂ) (p : ℝ × ℝ) :=
  (f p : ℂ)*factoredCos α p.1 z.1*factoredCos α p.2 z.2

noncomputable def factoredExtension (α : ℝ) (f : ℝ × ℝ → ℝ) (z : ℂ × ℂ) :=
  -((2*(4*π*α)/π:ℝ):ℂ)*(∫ p,factoredIntegrand α f z p ∂quadrantVolume)

theorem factored_cos_analytic (α t : ℝ) (z : ℂ) : AnalyticAt ℂ (factoredCos α t) z := by
  unfold factoredCos
  exact (Complex.analyticAt_cos.comp ((analyticAt_const).mul analyticAt_id)).sub
    ((rootCos_analytic _ _).comp ((analyticAt_id.pow 2).add analyticAt_const))

theorem factored_measurable (α : ℝ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) (z : ℂ × ℂ) :
    Measurable (factoredIntegrand α f z) := by
  unfold factoredIntegrand factoredCos rootCos
  fun_prop

theorem quadrant_ae_nonneg : ∀ᵐ p ∂quadrantVolume, 0≤p.1 ∧ 0≤p.2 := by
  unfold quadrantVolume
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)

theorem factored_majorant {α : ℝ} (hα : 100≤α) (f : ℝ × ℝ → ℝ) (z : ℂ × ℂ)
    (h₁ : |z.1.im|≤1) (h₂ : |z.2.im|≤1) (p : ℝ × ℝ) (hp : 0≤p.1 ∧ 0≤p.2) :
    ‖factoredIntegrand α f z p‖ ≤ 64*|signedCardy α f p| := by
  have ha : 2≤α := by linarith
  have h := mul_le_mul (factored_cosine_bound hα hp.1 h₁) (factored_cosine_bound hα hp.2 h₂)
    (norm_nonneg _) (by linarith [physical_chiral_nonneg ha p.1])
  unfold factoredIntegrand signedCardy
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (mul_nonneg (physical_chiral_nonneg ha _) (physical_chiral_nonneg ha _))]
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (f p))]

theorem factored_polystrip_bound {α ε r : ℝ} (ha : 100≤α) (hε : 0<ε)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hs : ∀ p,f p.swap=f p)
    (hi : Integrable (fun p => |f p| * exp ((4*π*α+ε)*(p.1+p.2))) quadrantVolume)
    (hv : 0<(vacuumEvaluation α f).re) (hE : ∀ p,¬inDisk r p → 0≤f p)
    (z : ℂ × ℂ) (h₁ : |z.1.im|≤1) (h₂ : |z.2.im|≤1) :
    ‖factoredExtension α f z‖ ≤ 150*(4*π*α)*(∫ p in {p | inDisk r p},|signedCardy α f p| ∂quadrantVolume) := by
  have hα : 2≤α := by linarith
  obtain ⟨iw,jp,gap⟩ := vacuum_disk_imbalance hα hε hf hs hi hv hE
  let A := 4*π*α
  have Ap : 0<A := by dsimp [A]; positivity
  have md : MeasurableSet {p | inDisk r p} := measurableSet_le
    (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const
  have decomp := integral_add_compl md iw.abs
  have B := norm_integral_le_of_norm_le (iw.abs.const_mul 64)
    (quadrant_ae_nonneg.mono (fun p hp => factored_majorant ha f z h₁ h₂ p hp))
  rw [integral_const_mul] at B
  unfold factoredExtension
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have fac : 2*A/π ≤ A := (div_le_iff₀ pi_pos).2 (by nlinarith only [mul_le_mul_of_nonneg_left Real.two_le_pi Ap.le])
  apply (mul_le_mul_of_nonneg_right fac (norm_nonneg _)).trans
  have H := mul_le_mul_of_nonneg_left B Ap.le
  have total : (∫ p, |signedCardy α f p| ∂quadrantVolume) ≤
      2*(∫ p in {p | inDisk r p}, |signedCardy α f p| ∂quadrantVolume) := by linarith only [decomp,gap]
  change _ ≤ 150*A*_
  nlinarith only [H,mul_le_mul_of_nonneg_left total Ap.le,mul_nonneg Ap.le jp.le]

theorem factored_real_continuous {α : ℝ} (ha : 100≤α) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (iw : Integrable (signedCardy α f) quadrantVolume) :
    Continuous (fun p : ℝ × ℝ => factoredExtension α f ((p.1:ℂ),(p.2:ℂ))) := by
  unfold factoredExtension
  apply continuous_const.mul
  refine continuous_of_dominated (bound:=fun p => 64*|signedCardy α f p|)
    (fun _ => (factored_measurable _ hf _).aestronglyMeasurable) ?_ (iw.abs.const_mul 64) ?_
  · intro x
    exact quadrant_ae_nonneg.mono (fun p hp => factored_majorant ha f _ (by simp) (by simp) p hp)
  · filter_upwards with p
    have c (t : ℝ) : Continuous (factoredCos α t) := continuous_iff_continuousAt.mpr
      (fun z => (factored_cos_analytic α t z).continuousAt)
    exact (continuous_const.mul ((c p.1).comp (Complex.continuous_ofReal.comp continuous_fst))).mul
      ((c p.2).comp (Complex.continuous_ofReal.comp continuous_snd))

private theorem factored_even (α t : ℝ) (z : ℂ) : factoredCos α t (-z) = factoredCos α t z := by
  simp [factoredCos]

theorem factored_slice_even (α : ℝ) {f : ℝ × ℝ → ℝ} (hs : ∀ p,f p.swap=f p) (δ : ℝ) (z : ℂ) :
    diagonalSlice (factoredExtension α f) δ (-z)=diagonalSlice (factoredExtension α f) δ z := by
  unfold diagonalSlice factoredExtension
  apply congrArg (fun x : ℂ => -((2*(4*π*α)/π:ℝ):ℂ)*x)
  refine Eq.trans ?_ (integral_prod_swap (μ:=(volume : Measure ℝ).restrict (Ici 0))
    (ν:=(volume : Measure ℝ).restrict (Ici 0)) (factoredIntegrand α f (z+(δ:ℂ),z-(δ:ℂ))))
  apply integral_congr_ae
  filter_upwards with p
  simp only [factoredIntegrand,show p.swap.1=p.2 from rfl,show p.swap.2=p.1 from rfl,hs,
    show -z+(δ:ℂ)=-(z-(δ:ℂ)) by ring,show -z-(δ:ℂ)=-(z+(δ:ℂ)) by ring,factored_even]
  ring

end ModularTwelve
