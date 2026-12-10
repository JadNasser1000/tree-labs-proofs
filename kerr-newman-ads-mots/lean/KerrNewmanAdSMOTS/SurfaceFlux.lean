module
public import KerrNewmanAdSMOTS.SphereHorizon
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! All four observables evaluated directly in the two-disk sphere's original
latitude. The area form is density(z) dz dφ. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereHorizon.Data
open Real Set MeasureTheory
open scoped Topology ContDiff
variable (D : Data)
def surface (g : ℝ → ℝ) := 2*π*∫ z in (-1:ℝ)..1, D.density z*g z
def area := D.surface (fun _ => 1)
def charge (g : ℝ → ℝ) := D.surface g/(4*π)
def emPotential (g : ℝ → ℝ) := Flux.potential (fun z => D.density z*g z)
def spinDensity (t : ℝ) := (1-t^2)*D.B t +
  D.emPotential D.electric.rep t*D.magnetic.rep t - D.emPotential D.magnetic.rep t*D.electric.rep t
def spin := D.surface D.spinDensity/(8*π)

theorem density_cont : Continuous D.density :=
  ((D.raw.smoothE.continuous.mul D.raw.smoothH.continuous).sub
    (((continuous_const.sub (continuous_id.pow 2)).pow 2).mul (D.raw.smoothC.continuous.pow 2))).sqrt

theorem substitute (g : ℝ → ℝ) (hg : Continuous g) (z : ℝ) :
    (∫ t in (-1:ℝ)..z, D.polar.jac t*g t) =
    ∫ x in (-1:ℝ)..D.polar.areaOfHeight z, g (D.polar.heightOfArea x) := by
  have h := intervalIntegral.integral_deriv_smul_comp (a:=(-1:ℝ)) (b:=z)
    (fun x _ => D.polar.forward_deriv x) (LatitudeFields.jac_smooth D.polar).continuous.continuousOn
    (hg.comp D.polar.heightOfArea_smooth.continuous)
  simpa only [Function.comp_apply,D.polar.inverse_forward,smul_eq_mul,D.polar.forward_ends.1] using h

theorem density_scale {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    D.density t=D.polar.radiusSq*D.polar.jac t := by
  rw [D.density_eq ht,PolarMetric.jac]; field_simp [D.polar.radiusSq_pos.ne']

theorem cumulative (g : ℝ → ℝ) (hg : Continuous g) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    (∫ t in (-1:ℝ)..z, D.density t*g t) =
      D.polar.radiusSq*∫ x in (-1:ℝ)..D.polar.areaOfHeight z, g (D.polar.heightOfArea x) := by
  rw [← D.substitute g hg,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.1] at ht
  dsimp only
  rw [D.density_scale ⟨ht.1,ht.2.trans hz.2⟩,mul_assoc]

theorem surface_eq (g : ℝ → ℝ) (hg : Continuous g) : D.surface g =
    Flux.angularIntegral (sqrt D.polar.radiusSq) (fun x => g (D.polar.heightOfArea x)) := by
  rw [surface,D.cumulative g hg (z:=1) (by constructor <;> norm_num),D.polar.forward_ends.2,
    Flux.integrate_angle,sq_sqrt D.polar.radiusSq_pos.le]
  ring

theorem area_eq : D.area=4*π*D.polar.radiusSq := by
  rw [area,D.surface_eq _ continuous_const,Flux.integrate_angle,sq_sqrt D.polar.radiusSq_pos.le]
  simp; ring

theorem coord_inverse (x : ℝ) : D.polar.areaOfHeight (D.polar.heightOfArea x)=x :=
  D.polar.inverse_mono.injective (D.polar.inverse_forward _)

theorem potential_eq (g : ℝ → ℝ) (hg : Continuous g) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    D.emPotential g (D.polar.heightOfArea x)=sqrt D.polar.radiusSq *
      Flux.potential (fun x => sqrt D.polar.radiusSq*g (D.polar.heightOfArea x)) x := by
  unfold emPotential Flux.potential
  rw [D.cumulative g hg (D.polar.inverse_maps.1 hx),D.coord_inverse,
    D.cumulative g hg (z:=1) (by constructor <;> norm_num),D.polar.forward_ends.2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have sq := sq_sqrt D.polar.radiusSq_pos.le
  linear_combination (-(∫ t in (-1:ℝ)..x, g (D.polar.heightOfArea t))+
    (∫ t in (-1:ℝ)..1, g (D.polar.heightOfArea t))/2)*sq

theorem spin_eq : D.spin=Flux.totalSpin (D.fields.fields D.polar).reduced (sqrt D.polar.radiusSq) := by
  have ep (g : ℝ → ℝ) (hg : Continuous g) : Continuous (D.emPotential g) :=
    continuous_iff_continuousAt.2 (fun x => ((Flux.pole_gauge _ (D.density_cont.mul hg)).1 x).continuousAt)
  have cs : Continuous D.spinDensity :=
    (((continuous_const.sub (continuous_id.pow 2)).mul D.form_coefficients.2.1.continuous).add
      ((ep _ D.electric.reg.continuous).mul D.magnetic.reg.continuous)).sub
      ((ep _ D.magnetic.reg.continuous).mul D.electric.reg.continuous)
  rw [spin,D.surface_eq _ cs,Flux.totalSpin,Flux.integrate_angle,Flux.integrate_angle]
  congr 2
  apply intervalIntegral.integral_congr
  intro x hx; rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
  let z := D.polar.heightOfArea x
  have az : D.polar.curved.angular x*(D.polar.radiusSq*D.B z/(D.polar.h z)^2)=(1-z^2)*D.B z := by
    rw [D.polar.angular_native hx]
    change ((1-z^2)*(D.polar.h z)^2/D.polar.radiusSq)*_=_
    field_simp [D.polar.radiusSq_pos.ne',(D.polar.h_pos z).ne']
  unfold spinDensity
  dsimp only
  rw [D.potential_eq _ D.electric.reg.continuous hx,D.potential_eq _ D.magnetic.reg.continuous hx]
  unfold Flux.spinDensity
  change _=D.polar.curved.angular x*(D.polar.radiusSq*D.B z/(D.polar.h z)^2)+
    _*(sqrt D.polar.radiusSq*D.magnetic.rep z/sqrt D.polar.radiusSq)-
    _*(sqrt D.polar.radiusSq*D.electric.rep z/sqrt D.polar.radiusSq)
  rw [az]; field_simp [(sqrt_pos.mpr D.polar.radiusSq_pos).ne']; rfl

/-- Direct area, charges and angular momentum of the original sphere data.
Only the sign of the intrinsic past-null operator is a stability input. -/
theorem surface_bound (speed : Scalar) (pos : ∀ p, 0<speed.fn p)
    (stable : ∀ t ∈ Ioo (-1:ℝ) 1, 0 ≤ D.intrinsic speed t) (hΛ : D.Λ*D.area<4*π) :
    let Q2 := (D.charge D.electric.rep)^2+(D.charge D.magnetic.rep)^2
    (8*π*D.spin)^2+(4*π*Q2)^2 ≤ D.area^2*(1-D.Λ*D.area/(4*π))*
      (1-D.Λ*D.area/(12*π))-(2/3:ℝ)*D.Λ*D.area^2*Q2 := by
  rw [D.area_eq] at hΛ
  dsimp only
  rw [D.spin_eq,D.area_eq,charge,charge,D.surface_eq _ D.electric.reg.continuous,D.surface_eq _ D.magnetic.reg.continuous]
  exact D.physical_bound speed pos stable hΛ

end KerrNewmanAdSMOTS.SphereHorizon.Data
