import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace ModularTwelve
open MeasureTheory Real Set

noncomputable def spinEnergy (α : ℝ) (p : ℝ × ℝ) := α*(p.1^2+p.2^2)

/-- The Jacobian for the physical one-dimensional energy E = α r². -/
theorem spin_energy_substitution {α : ℝ} (ha : 0<α) (G : ℝ → ℝ) :
    (2*α)*(∫ r in Ioi (0:ℝ),r*G (α*r^2))=∫ E in Ioi (0:ℝ),G E := by
  have sub := integral_comp_rpow_Ioi_of_pos (g:=fun t => G (α*t)) (show (0:ℝ)<2 by norm_num)
  have scale := integral_comp_mul_left_Ioi' G 0 ha
  simp only [mul_zero,smul_eq_mul] at scale
  norm_num [Real.rpow_two,smul_eq_mul] at sub
  simp_rw [mul_assoc,integral_const_mul] at sub
  rw [←scale,←sub]
  ring

/-- Full-plane polar integration for an arbitrary continuous integrable real observable. -/
theorem plane_to_energy {α : ℝ} (ha : 0<α) (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hi : Integrable f) (G : ℝ → ℝ)
    (mean : ∀ r : ℝ,0<r → (∫ θ in (0:ℝ)..2*π,f (r*cos θ,r*sin θ))=2*π*G (α*r^2)) :
    (∫ p,f p)=(π/α)*(∫ E in Ioi (0:ℝ),G E) := by
  let q := fun p : ℝ × ℝ => p.1*f (polarCoord.symm p)
  have cq : Continuous q := by dsimp [q]; fun_prop
  have qi : IntegrableOn q polarCoord.target := by
    refine ⟨cq.aestronglyMeasurable, ?_⟩
    have h := lintegral_comp_polarCoord_symm (fun p => ‖f p‖ₑ)
    have eq : (∫⁻ p in polarCoord.target, ‖q p‖ₑ) = ∫⁻ p, ‖f p‖ₑ := by
      rw [←h]
      apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      dsimp only [q]
      rw [eNorm_mul,Real.eNorm_of_nonneg (le_of_lt hp.1)]
      rfl
    exact eq.trans_lt hi.2
  have pg := integral_comp_polarCoord_symm f
  change (∫ p in polarCoord.target,q p)=∫ p,f p at pg
  have pform : (∫ p,f p)=(∫ r in Ioi (0:ℝ),r*(2*π)*G (α*r^2)) := by
    rw [←pg]
    change (∫ p in (Ioi (0:ℝ) ×ˢ Ioo (-π) π),q p ∂volume.prod volume)=_
    rw [setIntegral_prod _ qi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    let L := fun θ : ℝ => f (r*cos θ,r*sin θ)
    have per : Function.Periodic L (2*π) := fun x => by simp [L]
    have shift := per.intervalIntegral_add_eq (-π) 0
    have eq : (∫ θ in Ioo (-π) π,L θ) = ∫ θ in (0:ℝ)..2*π,L θ := by
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π)]
      simpa [show -π+2*π=π by ring] using shift
    change (∫ θ in Ioo (-π) π,r*L θ)=_
    rw [integral_const_mul,eq,mean r hr]
    ring
  simp_rw [show ∀ r : ℝ,r*(2*π)*G (α*r^2)=(2*π)*(r*G (α*r^2)) by intro r; ring,integral_const_mul] at pform
  rw [pform,←spin_energy_substitution ha G,←mul_assoc]
  congr 1
  field_simp

/-- Fubini on the four quadrants and polar substitution, with the actual energy Jacobian. -/
theorem even_plane_to_energy {α : ℝ} (ha : 0<α) (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hi : Integrable f)
    (even : ∀ x y : ℝ,f (|x|,|y|)=f (x,y)) (G : ℝ → ℝ)
    (mean : ∀ r : ℝ,0<r → (∫ θ in (0:ℝ)..2*π,f (r*cos θ,r*sin θ))=2*π*G (α*r^2)) :
    (∫ p,f p ∂((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ))))) =
      π/(4*α)*(∫ E in Ioi (0:ℝ),G E) := by
  have P := plane_to_energy ha f hf hi G mean
  have full : (∫ p,f p)=4*(∫ p,f p ∂((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ))))) := by
    have H : Integrable f ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ)))) := by
      rw [Measure.prod_restrict]; exact hi.integrableOn
    change (∫ p,f p ∂volume.prod volume)=_
    rw [integral_prod f hi,integral_prod f H]
    have ex (x y : ℝ) : f (|x|,y)=f (x,y) := by
      rw [←even (|x|) y,abs_abs,even]
    have ey (x y : ℝ) : f (x,|y|)=f (x,y) := by
      rw [←even x (|y|),abs_abs,even]
    have h1 (x : ℝ) : (∫ y,f (x,y))=2*(∫ y in Ici (0:ℝ),f (x,y)) := by
      rw [integral_Ici_eq_integral_Ioi,←integral_comp_abs]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => (ey x y).symm)
    simp_rw [h1]
    rw [integral_const_mul,integral_Ici_eq_integral_Ioi (f:=fun x => ∫ y in Ici (0:ℝ), f (x,y))]
    have h2 := integral_comp_abs (f:=fun x => ∫ y in Ici (0:ℝ),f (x,y))
    simp_rw [ex] at h2
    rw [h2]; ring
  rw [full] at P
  linear_combination P/4
end ModularTwelve
