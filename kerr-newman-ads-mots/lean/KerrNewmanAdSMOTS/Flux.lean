module
public import KerrNewmanAdSMOTS.HorizonFrame
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Flux and angular momentum from the area chart. The physical surface
integral is over the full azimuth of length 2π and the complete meridian. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.Flux
open Set Real MeasureTheory

def angularIntegral (R : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, ∫ _φ in (0:ℝ)..(2*π), R^2*g x

theorem integrate_angle (R : ℝ) (g : ℝ → ℝ) :
    angularIntegral R g = (2*π*R^2)*(∫ x in (-1:ℝ)..1, g x) := by
  unfold angularIntegral
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_const_mul]

def charge (R : ℝ) (field : ℝ → ℝ) : ℝ := angularIntegral R field / (4*π)

def potential (e : ℝ → ℝ) (x : ℝ) :=
  (∫ t in (-1:ℝ)..x, e t) - (∫ t in (-1:ℝ)..1, e t)/2

theorem pole_gauge (e : ℝ → ℝ) (he : Continuous e) :
    (∀ x, HasDerivAt (potential e) (e x) x) ∧
    potential e (-1) = -(∫ t in (-1:ℝ)..1, e t)/2 ∧
    potential e 1 = (∫ t in (-1:ℝ)..1, e t)/2 := by
  refine ⟨fun x => ((he.integral_hasStrictDerivAt (-1) x).hasDerivAt.sub_const _),?_,?_⟩ <;>
    simp [potential] <;> ring

theorem charge_of_potential (R : ℝ) (hR : 0 < R) (ψ e : ℝ → ℝ) (q : ℝ)
    (derivative : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt ψ (e x) x)
    (cont : ContinuousOn e (Icc (-1:ℝ) 1))
    (left : ψ (-1) = -q) (right : ψ 1 = q) :
    charge R (fun x => e x/R) = R*q := by
  have ft : ∫ x in (-1:ℝ)..1, e x = ψ 1-ψ (-1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx; exact derivative x (by simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hx)
    · apply ContinuousOn.intervalIntegrable
      simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using cont
  rw [charge,integrate_angle,intervalIntegral.integral_div,ft,right,left]
  have hπ := Real.pi_ne_zero
  field_simp; ring

def spinDensity (D : ReducedData) (R x : ℝ) :=
  D.f x * D.w x + (R*D.ψE x)*(D.ψB' x/R) - (R*D.ψB x)*(D.ψE' x/R)

def totalSpin (D : ReducedData) (R : ℝ) := angularIntegral R (spinDensity D R) / (8*π)

theorem spin_normalization (D : ReducedData) (R : ℝ) (hr : 0 < R) :
    D.Jtot = (8*π*totalSpin D R)/(4*π*R^2) := by
  have eq : spinDensity D R = fun x => D.f x*D.w x +
      (D.ψE x*D.ψB' x-D.ψB x*D.ψE' x) := by
    funext x; unfold spinDensity; field_simp; ring
  rw [totalSpin,integrate_angle,eq,ReducedData.Jtot]
  have hπ := Real.pi_ne_zero
  field_simp; ring

/-- No identification of the reduced spin or charge with physical numbers
is assumed here. The quantities are the surface integrals themselves in the
given canonical area chart, with area 4πR². -/
theorem reduced_flux_inequality (D : StableReducedData) (R Λ : ℝ)
    (hr : 0 < R) (hΛ : Λ*(4*π*R^2) < 4*π) (cosmo : D.μ = -Λ*R^2) :
    let area := 4*π*R^2
    let QE := charge R (fun x => D.ψE' x/R)
    let QB := charge R (fun x => D.ψB' x/R)
    let Q2 := QE^2+QB^2
    (8*π*totalSpin D.toReducedData R)^2 + (4*π*Q2)^2 ≤
      area^2*(1-Λ*area/(4*π))*(1-Λ*area/(12*π)) - (2/3:ℝ)*Λ*area^2*Q2 := by
  dsimp only
  apply HorizonFrame.reduced_physical_inequality D _ _ _ _ (by positivity) hΛ
  · rw [cosmo]; field_simp
  · exact spin_normalization _ _ hr
  · rw [charge_of_potential R hr D.ψE _ _ D.hψE_deriv D.hψE'_cont D.hψE_bdy_neg D.hψE_bdy_pos,
        charge_of_potential R hr D.ψB _ _ D.hψB_deriv D.hψB'_cont D.hψB_bdy_neg D.hψB_bdy_pos,
        ReducedData.q]
    have hπ := Real.pi_ne_zero
    field_simp

/-- No identification of the reduced spin or charge with physical numbers
is assumed here. The quantities are the surface integrals themselves in the
given canonical area chart, with area 4πR². -/
theorem horizon_flux_inequality (D : HorizonFrame.StableCharts) (R Λ : ℝ)
    (hr : 0 < R) (hΛ : Λ*(4*π*R^2) < 4*π) (cosmo : D.μ = -Λ*R^2) :
    let area := 4*π*R^2
    let QE := charge R (fun x => D.ψE' x/R)
    let QB := charge R (fun x => D.ψB' x/R)
    let Q2 := QE^2+QB^2
    (8*π*totalSpin D.toReducedData R)^2 + (4*π*Q2)^2 ≤
      area^2*(1-Λ*area/(4*π))*(1-Λ*area/(12*π)) - (2/3:ℝ)*Λ*area^2*Q2 :=
  reduced_flux_inequality D.toStable R Λ hr hΛ cosmo

end KerrNewmanAdSMOTS.Flux
