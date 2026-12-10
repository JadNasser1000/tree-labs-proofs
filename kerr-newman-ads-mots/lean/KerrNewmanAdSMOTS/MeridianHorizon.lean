module
public import KerrNewmanAdSMOTS.Flux
public import KerrNewmanAdSMOTS.RegularMetric

/-! The physical inequality directly from a regular meridian, normal fields,
a rotation one-form and compatible stable null charts. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS
open Set Real MeasureTheory Meridian Flux HorizonFrame NullVariation

/-- Normal fields are radius-scaled; w and omegaX are the coefficients of
the rotation one-form omegaX dx + f w dφ in the normalized area chart. -/
structure MeridianFields extends CurvedMeridian where
  Λ : ℝ
  electric : ℝ → ℝ
  magnetic : ℝ → ℝ
  electric_cont : Continuous electric
  magnetic_cont : Continuous magnetic
  w : ℝ → ℝ
  omegaX : ℝ → ℝ
  omegaX' : ℝ → ℝ
  matter : ℝ → ℝ
  w_cont : ContinuousOn w (Icc (-1:ℝ) 1)
  omega_deriv : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt omegaX (omegaX' x) x
  omega'_cont : ContinuousOn omegaX' (Icc (-1:ℝ) 1)
  matter_cont : ContinuousOn matter (Icc (-1:ℝ) 1)
  matter_nonneg : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ matter x

namespace MeridianFields
variable (D : MeridianFields)
def reduced : ReducedData := by
  have metric := D.canonical_metric
  have E := pole_gauge D.electric D.electric_cont
  have B := pole_gauge D.magnetic D.magnetic_cont
  exact {
    μ := -D.Λ*D.r2
    qE := (∫ x in (-1:ℝ)..1, D.electric x)/2
    qM := (∫ x in (-1:ℝ)..1, D.magnetic x)/2
    f := D.angular, f' := D.first, f'' := D.dd
    w := D.w, ωx := D.omegaX, ωx' := D.omegaX'
    ψE := potential D.electric, ψE' := D.electric
    ψB := potential D.magnetic, ψB' := D.magnetic
    S := D.matter, hf_pos := metric.positive
    hf_bdy_neg := metric.southValue, hf_bdy_pos := metric.northValue
    hf'_bdy_neg := metric.southSlope, hf'_bdy_pos := metric.northSlope
    hf_deriv := fun x _ => metric.derivative x, hf'_deriv := fun x _ => metric.second x
    hf''_cont := metric.continuousSecond.continuousOn
    hw_cont := D.w_cont, hωx_deriv := D.omega_deriv, hωx'_cont := D.omega'_cont
    hψE_deriv := fun x _ => E.1 x,hψB_deriv := fun x _ => B.1 x
    hψE'_cont := D.electric_cont.continuousOn,hψB'_cont := D.magnetic_cont.continuousOn
    hψE_bdy_neg := by simpa only [neg_div] using E.2.1,hψE_bdy_pos := E.2.2
    hψB_bdy_neg := by simpa only [neg_div] using B.2.1,hψB_bdy_pos := B.2.2
    hS_cont := D.matter_cont,hS_nonneg := D.matter_nonneg }

end MeridianFields

structure StableMeridian extends MeridianFields where
  speed : ℝ → ℝ
  speed' : ℝ → ℝ
  speed'' : ℝ → ℝ
  speed_pos : ∀ x ∈ Icc (-1:ℝ) 1, 0 < speed x
  speed_deriv : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt speed (speed' x) x
  speed_second : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt speed' (speed'' x) x
  speed_cont : ContinuousOn speed'' (Icc (-1:ℝ) 1)
  nullCharts : ∀ x ∈ Ioo (-1:ℝ) 1, ∃ (m : MetricJet) (v : Speed) (a : Along m v.b),
    Compatible toMeridianFields.reduced speed speed' speed'' x m v ∧
      0 ≤ _root_.deriv (expansion v a).fn 0

namespace StableMeridian
variable (D : StableMeridian)
def charts : StableCharts := {
  D.toMeridianFields.reduced with
  s := D.speed, ds := D.speed', dds := D.speed'', positive := D.speed_pos
  first := D.speed_deriv, second := D.speed_second, continuousSecond := D.speed_cont
  stable := D.nullCharts }

/-- The radius, spin and both charges are fixed by the data. No boundary
conditions on an area-coordinate profile or electromagnetic potential,
spin normalization, or reduced supersolution are additional hypotheses. -/
theorem physical_bound (hΛ : D.Λ*(4*π*D.r2) < 4*π) :
    let R := sqrt D.r2
    let area := 4*π*D.r2
    let QE := charge R (fun x => D.electric x/R)
    let QB := charge R (fun x => D.magnetic x/R)
    let Q2 := QE^2+QB^2
    let J := angularIntegral R (fun x => D.angular x * D.w x +
      (R*potential D.electric x)*(D.magnetic x/R) -
      (R*potential D.magnetic x)*(D.electric x/R)) / (8*π)
    (8*π*J)^2 + (4*π*Q2)^2 ≤
      area^2*(1-D.Λ*area/(4*π))*(1-D.Λ*area/(12*π)) - (2/3:ℝ)*D.Λ*area^2*Q2 := by
  have hs := Real.sq_sqrt D.radius_pos.le
  have h := horizon_flux_inequality D.charts (sqrt D.r2) D.Λ (Real.sqrt_pos.mpr D.radius_pos)
    (by simpa only [hs] using hΛ) (by rw [hs]; rfl)
  dsimp only at h ⊢
  rw [hs] at h
  exact h

end StableMeridian
end KerrNewmanAdSMOTS
