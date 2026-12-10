module
public import KerrNewmanAdSMOTS.PolarGauge
public import KerrNewmanAdSMOTS.MeridianHorizon
/-! Tensor and derivative transport between physical latitude z and
normalized area x. The area Jacobian is h(z)v(z)/R². -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.PolarMetric
open Set Real Meridian
open scoped ContDiff Topology
variable (P : PolarMetric)
def areaOfHeight (z : ℝ) := -1+(P.areaClock.arc z - P.areaClock.arc (-1))/P.radiusSq
def jac (z : ℝ) := P.h z*P.v z/P.radiusSq
def conduct (z : ℝ) := (1-z^2)*P.h z/P.v z
def orbitSq (z : ℝ) := (1-z^2)*(P.h z)^2/P.radiusSq

theorem jac_pos (z : ℝ) : 0<P.jac z := div_pos (mul_pos (P.h_pos z) (P.v_pos z)) P.radiusSq_pos

theorem forward_deriv (z : ℝ) : HasDerivAt P.areaOfHeight (P.jac z) z :=
  (((P.areaClock.arc_deriv z).sub_const _).div_const _).const_add _

theorem inverse_deriv (x : ℝ) : HasDerivAt P.heightOfArea (P.jac (P.heightOfArea x))⁻¹ x := by
  have h := (P.areaClock.inv_deriv (P.areaClock.arc (-1)+(x+1)*P.radiusSq)).comp x
    ((((hasDerivAt_id x).add_const 1).mul_const P.radiusSq).const_add (P.areaClock.arc (-1)))
  convert h using 1
  · rfl
  · change (P.h (P.heightOfArea x)*P.v (P.heightOfArea x)/P.radiusSq)⁻¹ =
        (P.h (P.heightOfArea x)*P.v (P.heightOfArea x))⁻¹ * (1*P.radiusSq)
    simp [div_eq_mul_inv, mul_comm]

theorem inverse_forward (z : ℝ) : P.heightOfArea (P.areaOfHeight z)=z := by
  apply P.areaClock.chart.symm_apply_eq.mpr
  rw [ArcLength.Clock.chart_apply]; unfold areaOfHeight
  field_simp [P.radiusSq_pos.ne']; ring

theorem forward_ends : P.areaOfHeight (-1) = -1 ∧ P.areaOfHeight 1=1 := by
  have hp := P.radiusSq_pos.ne'
  constructor
  · simp [areaOfHeight]
  · unfold areaOfHeight
    have eq : P.areaClock.arc 1-P.areaClock.arc (-1)=2*P.radiusSq := by unfold radiusSq; ring
    rw [eq]; field_simp; ring

theorem inverse_mono : StrictMono P.heightOfArea :=
  strictMono_of_deriv_pos fun x => by rw [(P.inverse_deriv x).deriv]; exact inv_pos.mpr (P.jac_pos _)

theorem inverse_ends : P.heightOfArea (-1)= -1 ∧ P.heightOfArea 1=1 := by
  constructor
  · simpa only [P.forward_ends.1] using P.inverse_forward (-1)
  · simpa only [P.forward_ends.2] using P.inverse_forward 1

theorem inverse_maps : MapsTo P.heightOfArea (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
    MapsTo P.heightOfArea (Ioo (-1:ℝ) 1) (Ioo (-1:ℝ) 1) := by
  constructor <;> intro x hx
  · exact ⟨P.inverse_ends.1 ▸ P.inverse_mono.monotone hx.1,P.inverse_ends.2 ▸ P.inverse_mono.monotone hx.2⟩
  · exact ⟨P.inverse_ends.1 ▸ P.inverse_mono hx.1,P.inverse_ends.2 ▸ P.inverse_mono hx.2⟩

theorem native_height {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    P.height (P.curved.arc x) = P.heightOfArea x := by
  have c := P.curved.coord_arc hx
  change coord P.radius P.radiusSq (P.curved.arc x) = x at c
  exact (P.heightOfArea_coord _).symm.trans (congrArg P.heightOfArea c)

theorem angular_native {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    P.curved.angular x = P.orbitSq (P.heightOfArea x) := by
  rw [P.curved.angular_value hx,← P.native_height hx]
  change (sin (P.angle _) * P.h _)^2/P.radiusSq = (1-(-cos (P.angle _))^2)*(P.h _)^2/P.radiusSq
  rw [mul_pow]
  have e := Real.sin_sq_add_cos_sq (P.angle (P.curved.arc x))
  congr 2; nlinarith only [e]

theorem conductivity (z : ℝ) : P.orbitSq z / P.jac z = P.conduct z := by
  unfold orbitSq jac conduct
  field_simp [(P.h_pos z).ne',(P.v_pos z).ne',P.radiusSq_pos.ne']

theorem curvature_native (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    -P.curved.dd x/2 = P.radiusSq * (-deriv P.slopeAt (P.heightOfArea x) /
      (P.v (P.heightOfArea x)*P.h (P.heightOfArea x))) := by
  unfold Meridian.CurvedMeridian.dd
  change -(-2*P.radiusSq*P.gauss (P.curved.arc x))/2=_
  rw [gauss,P.native_height hx]; ring

end KerrNewmanAdSMOTS.PolarMetric
