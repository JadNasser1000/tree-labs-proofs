import WitnessDecay
import WitnessAngular
import VacuumCrossing

namespace ModularTwelve
open MeasureTheory Real Set

/-- Source convention (2.9), with real J₀ and energy E = |u|²/2. -/
noncomputable def spinTransform (g : ℝ → ℝ) (T : ℝ) :=
  2*π*(∫ E in Ioi (0:ℝ),g E*spinJ (4*π*√(E*T)))

theorem spin_quadrant_margin {α : ℝ} (ha : 0<α) {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    (ht : SpinlessTail α g) :
    Integrable (fun p : ℝ × ℝ => |g (spinEnergy α p)| *exp ((4*π*α+π/8)*(p.1+p.2)))
      quadrantVolume := by
  have h := (spinless_strict_margin ha gc ht).integrableOn (s:=Ici (0:ℝ) ×ˢ Ici (0:ℝ))
  rw [quadrantVolume,Measure.prod_restrict]
  apply h.congr_fun _ (measurableSet_Ici.prod measurableSet_Ici)
  intro p hp
  simp only [abs_of_nonneg (show 0≤p.1 from hp.1),abs_of_nonneg (show 0≤p.2 from hp.2)]

theorem spin_test_integrable {α : ℝ} (ha : 0<α) {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    (ht : SpinlessTail α g) {K : ℝ × ℝ → ℝ} (kc : Continuous K)
    (bound : ∀ p,|K p|≤exp ((4*π*α)*(|p.1|+|p.2|))) :
    Integrable (fun p => g (spinEnergy α p)*K p) := by
  apply (spinless_strict_margin ha gc ht).mono' ((spin_energy_continuous ha.le gc).mul kc).aestronglyMeasurable
  filter_upwards with p
  change ‖g (spinEnergy α p)*K p‖≤_
  rw [Real.norm_eq_abs,abs_mul]
  refine mul_le_mul_of_nonneg_left ((bound p).trans (exp_le_exp.mpr ?_)) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem spin_fourier_transfer {α : ℝ} (ha : 0<α) {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    (ht : SpinlessTail α g) (p : ℝ × ℝ) :
    fourierContinuation (4*π*α) (fun z => g (spinEnergy α z)) ((p.1:ℂ),(p.2:ℂ)) =
      ((-spinTransform g (spinEnergy α p):ℝ):ℂ) := by
  let A := 4*π*α
  let u := A*p.1
  let v := A*p.2
  let K := fun z : ℝ × ℝ => cos (u*z.1)*cos (v*z.2)
  have ki := spin_test_integrable ha gc ht (K:=K) (by dsimp [K]; fun_prop) (fun z => by
    dsimp only [K]
    rw [abs_mul]
    refine ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)).trans ?_
    exact Real.one_le_exp (by positivity))
  have H := spin_product_integral ha g cos spinJ u v gc continuous_cos cos_neg spin_cosine_product ki
  have arg (E : ℝ) (hE : 0≤E) : √(E/α*(u^2+v^2))=4*π*√(E*spinEnergy α p) := by
    have ep : 0≤spinEnergy α p := by unfold spinEnergy; positivity
    have h : E/α*(u^2+v^2)=(4*π*√(E*spinEnergy α p))^2 := by
      rw [mul_pow (4*π),Real.sq_sqrt (mul_nonneg hE ep)]
      dsimp only [u,v,A,spinEnergy]; field_simp
    rw [h,Real.sqrt_sq (by positivity)]
  have J : (∫ E in Ioi (0:ℝ),g E*spinJ (√(E/α*(u^2+v^2)))) =
      ∫ E in Ioi (0:ℝ),g E*spinJ (4*π*√(E*spinEnergy α p)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro E hE
    dsimp only
    rw [arg E (le_of_lt (show 0<E from hE))]
  rw [J] at H
  change (2*A/π)*(∫ z,g (spinEnergy α z)*K z ∂quadrantVolume)=spinTransform g (spinEnergy α p) at H
  rw [←H]
  unfold fourierContinuation
  rw [Complex.ofReal_neg,Complex.ofReal_mul,←integral_complex_ofReal,neg_mul]
  congr 2
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [K,u,v,A]
  push_cast
  ring_nf
end ModularTwelve
