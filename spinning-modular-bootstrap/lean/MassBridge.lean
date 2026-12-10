import InteriorMass
import VacuumMass

namespace ModularTwelve
open Real Set Filter MeasureTheory
open scoped ENNReal Topology

private theorem quadrant_open : volume.restrict (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))=quadrantVolume := by
  change (volume.prod volume).restrict _=_
  rw [←Measure.prod_restrict,restrict_Ioi_eq_restrict_Ici]
  rfl

private theorem quadrant_closed : volume.restrict (Ici (0:ℝ) ×ˢ Ici (0:ℝ))=quadrantVolume :=
  (Measure.prod_restrict _ _).symm

private theorem plane_eq (α : ℝ) : cardyPlane α (Ioi 0) (Ioi 0)=quadrantVolume.withDensity (planeWeight α) := by
  simp [cardyPlane,quadrant_open]

theorem cardy_abs_mass {α : ℝ} (hα : 2≤α) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hi : Integrable (signedCardy α f) quadrantVolume) :
    (∫⁻ p in B,ENNReal.ofReal |f p| ∂cardyPlane α (Ioi 0) (Ioi 0)) =
      ENNReal.ofReal (∫ p in B,|signedCardy α f p| ∂quadrantVolume) := by
  have hm : Measurable (planeWeight α) := by unfold planeWeight vacuumChiral chiral; fun_prop
  rw [plane_eq,restrict_withDensity hB,lintegral_withDensity_eq_lintegral_mul (g:=fun p => ENNReal.ofReal |f p|) _ hm
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)),
    ofReal_integral_eq_lintegral_ofReal hi.abs.integrableOn (ae_of_all _ fun p => abs_nonneg _)]
  apply lintegral_congr
  intro p
  dsimp [planeWeight,signedCardy]
  simp only [abs_mul,abs_of_nonneg (physical_chiral_nonneg hα _),ENNReal.ofReal_mul
    (abs_nonneg _),ENNReal.ofReal_mul (physical_chiral_nonneg hα _)]
  ring

private theorem quadrant_indicator (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (V : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p,quadrantPart (B.indicator V) p) = ∫⁻ p in B,V p ∂quadrantVolume := by
  have eq : quadrantPart (B.indicator V) = (Ici (0:ℝ) ×ˢ Ici (0:ℝ)).indicator (B.indicator V) := by
    funext p
    change (if _ then _ else _)=_
    by_cases hp : p ∈ (Ici (0:ℝ) ×ˢ Ici (0:ℝ))
    · simp only [Set.indicator_of_mem hp,ite_eq_left (show 0≤p.1 ∧ 0≤p.2 from hp)]
    · simp only [Set.indicator_of_notMem hp,ite_eq_right (show ¬(0≤p.1 ∧ 0≤p.2) from hp)]
  rw [eq,lintegral_indicator (measurableSet_Ici.prod measurableSet_Ici),quadrant_closed,lintegral_indicator hB]

/-- Converts both actual folded-plane Cardy masses to the same weighted measure used
in the finite-difference estimates. -/
theorem quadrant_cardy_mass {α : ℝ} (hα : 2≤α) (F : ℂ × ℂ → ℂ)
    (hF : Measurable (fun p : ℝ × ℝ => F ((p.1:ℂ),(p.2:ℂ)))) (r : ℝ) :
    let μ := cardyPlane α (Ioi 0) (Ioi 0)
    let D := {p | inDisk r p}
    let U := fun p : ℝ × ℝ => ENNReal.ofReal ‖F ((p.1:ℂ),(p.2:ℂ))‖
    quadrantDiskMass r (physicalCardyDensity α F)=(∫⁻ p in D,U p ∂μ) ∧
    quadrantOutsideMass r (physicalCardyDensity α F)=(∫⁻ p in Dᶜ,U p ∂μ) := by
  have md : MeasurableSet {p | inDisk r p} := measurableSet_le
    (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const
  have aux (B : Set (ℝ × ℝ)) (hb : MeasurableSet B) :
      (∫⁻ p,quadrantPart (B.indicator (physicalCardyDensity α F)) p) =
      ∫⁻ p in B,ENNReal.ofReal ‖F ((p.1:ℂ),(p.2:ℂ))‖ ∂cardyPlane α (Ioi 0) (Ioi 0) := by
    have wm : Measurable (planeWeight α) := by unfold planeWeight vacuumChiral chiral; fun_prop
    rw [quadrant_indicator B hb,plane_eq,restrict_withDensity hb,
      lintegral_withDensity_eq_lintegral_mul (g:=fun p : ℝ × ℝ => ENNReal.ofReal ‖F ((p.1:ℂ),(p.2:ℂ))‖) _ wm (ENNReal.measurable_ofReal.comp hF.norm)]
    apply lintegral_congr
    intro x
    simp only [physicalCardyDensity,Pi.mul_apply,planeWeight,ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_mul (physical_chiral_nonneg hα _)]
    ring
  exact ⟨aux _ md,aux _ md.compl⟩

/-- The original vacuum-positive functional yields both required mixed-difference masses. -/
theorem difference_mass_inputs {α ε r : ℝ} (ha : 100≤α) (hε : 0<ε) (hr : 0≤r) (hr1 : r≤criticalSlit)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hs : ∀ p,f p.swap=f p)
    (hi : Integrable (fun p => |f p| *exp ((4*π*α+ε)*(p.1+p.2))) quadrantVolume)
    (hv : 0<(vacuumEvaluation α f).re) (hE : ∀ p,¬inDisk r p → 0≤f p)
    (hdec : Tendsto f (cocompact _) (𝓝 0)) :
    let μ := cardyPlane α (Ioi 0) (Ioi 0)
    let D := {p | inDisk r p}
    let J := ∫ p in D,|signedCardy α f p| ∂quadrantVolume
    let U := fun p => ENNReal.ofReal |mixedDifference α f p|
    0<J ∧ ENNReal.ofReal (J/3)<(∫⁻ p in D,U p ∂μ) ∧
      (∫⁻ p in Dᶜ,U p ∂μ) ≤ ENNReal.ofReal (4*J) := by
  let μ := cardyPlane α (Ioi 0) (Ioi 0)
  let D := {p | inDisk r p}
  let J := ∫ p in D,|signedCardy α f p| ∂quadrantVolume
  let U := fun p => ENNReal.ofReal |mixedDifference α f p|
  let L := ∫⁻ p in D,U p ∂μ
  let E := ∫⁻ p in Dᶜ,U p ∂μ
  have hα : 2≤α := by linarith
  have md : MeasurableSet D := measurableSet_le
    (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const
  obtain ⟨iw,jp,neg⟩ := vacuum_disk_imbalance hα hε hf hs hi hv hE
  change 0<J at jp
  have ebd : E≤ENNReal.ofReal (4*J) := by
    have K := exterior_difference_mass (r:=r) hα f hf
    change E ≤ 4*(∫⁻ p in Dᶜ,ENNReal.ofReal |f p| ∂μ) at K
    rw [cardy_abs_mass hα md.compl f hf iw] at K
    change (∫ p in Dᶜ,|signedCardy α f p| ∂quadrantVolume)<J at neg
    apply K.trans
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),show ENNReal.ofReal (4:ℝ)=4 by norm_num]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal neg.le) _
  refine ⟨jp,?_,ebd⟩
  change ENNReal.ofReal (J/3)<L
  by_contra! h
  have K := disk_telescope_mass ha hr hr1 f hf hdec
  change (∫⁻ p in D,ENNReal.ofReal |f p| ∂μ) ≤ L+ENNReal.ofReal (1/40)*(∫⁻ p,U p ∂μ) at K
  rw [cardy_abs_mass hα md f hf iw,←lintegral_add_compl U md] at K
  change ENNReal.ofReal J ≤ L+ENNReal.ofReal (1/40)*(L+E) at K
  have z := K.trans (add_le_add h (mul_le_mul_right (add_le_add h ebd) _))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by norm_num),
      ←ENNReal.ofReal_add (by positivity) (by positivity)] at z
  have := (ENNReal.ofReal_le_ofReal_iff (show 0≤J/3+(1/40)*(J/3+4*J) by positivity)).1 z
  linarith

end ModularTwelve
