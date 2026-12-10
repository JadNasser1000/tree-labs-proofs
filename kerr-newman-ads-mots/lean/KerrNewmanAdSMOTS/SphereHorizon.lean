module
public import KerrNewmanAdSMOTS.SphereAtlas
public import KerrNewmanAdSMOTS.PolarHorizon
/-! The intrinsic inequality directly on a standard rotation sphere. Regular
extensions are constructed from the two disks; metric, rotation form and
all scalar fields are supplied in their original charts. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereHorizon
open Set Real Filter SphereAtlas AxialSphere
open scoped ContDiff Topology

structure Scalar where
  fn : Sphere → ℝ
  invariant : ∀ u p, fn (rotate u p)=fn p
  smooth : ∀ (a : ℝ) (ha : a^2=1), ContDiff ℝ ∞ (fn ∘ SphereFields.meridian a ha)

def Scalar.rep (s : Scalar) := Classical.choose (SphereFields.representative s.fn s.invariant s.smooth)
theorem Scalar.reg (s : Scalar) : ContDiff ℝ 2 s.rep :=
  (Classical.choose_spec (SphereFields.representative s.fn s.invariant s.smooth)).1
theorem Scalar.at_point (s : Scalar) (p : Sphere) : s.rep (height p)=s.fn p :=
  (Classical.choose_spec (SphereFields.representative s.fn s.invariant s.smooth)).2 p

structure Data where
  metric : Metric
  form : OneForm metric
  electric : Scalar
  magnetic : Scalar
  matter : Scalar
  Λ : ℝ
  energy : ∀ p, 0 ≤ matter.fn p

namespace Data
variable (D : Data)
def raw : PolarGauge.Raw := Classical.choose (metric_geometry D.metric)
def polar := Classical.choose (PolarGauge.normalize D.raw)
def twist := Classical.choose (Classical.choose_spec (PolarGauge.normalize D.raw))
theorem normalization : ContDiff ℝ 2 D.twist ∧ ∀ z ∈ Icc (-1:ℝ) 1,
    D.polar.h z^2=D.raw.H z ∧ D.twist z*D.raw.H z=D.raw.C z ∧
    D.polar.v z^2*D.raw.H z=D.raw.E z*D.raw.H z-(1-z^2)^2*(D.raw.C z)^2 :=
  Classical.choose_spec (Classical.choose_spec (PolarGauge.normalize D.raw))

def A := Classical.choose (form_geometry D.metric D.form)
def B := Classical.choose (Classical.choose_spec (form_geometry D.metric D.form))
theorem form_coefficients : ContDiff ℝ 2 D.A ∧ ContDiff ℝ 2 D.B ∧
    EqOn D.A (radial D.form) StereographicMetric.interior ∧ EqOn D.B (azimuth D.form) StereographicMetric.interior :=
  Classical.choose_spec (Classical.choose_spec (form_geometry D.metric D.form))

def fields : LatitudeFields := {
  Λ := D.Λ, A := D.A, B := D.B, twist := D.twist
  a_reg := D.form_coefficients.1, b_reg := D.form_coefficients.2.1, twist_reg := D.normalization.1
  electric := D.electric.rep, magnetic := D.magnetic.rep, matter := D.matter.rep
  e_cont := D.electric.reg.continuous, b_cont := D.magnetic.reg.continuous, m_cont := D.matter.reg.continuous
  m_pos := fun t ht => by
    change 0 ≤ D.matter.rep (height (sectionPoint ⟨t,ht⟩))
    rw [D.matter.at_point]; exact D.energy _ }

/-- The square root of the metric determinant in the original latitude chart. -/
def density (t : ℝ) := sqrt (D.raw.E t*D.raw.H t-(1-t^2)^2*(D.raw.C t)^2)
def orbit (t : ℝ) := (1-t^2)*D.raw.H t
def conductivity (t : ℝ) := D.orbit t/D.density t
def slope (t : ℝ) := deriv D.orbit t/(2*D.density t)
def horizontal (t : ℝ) := D.A t-(D.raw.C t/D.raw.H t)*(1-t^2)*D.B t

theorem density_eq {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : D.density t=D.polar.h t*D.polar.v t := by
  obtain ⟨h,_,v⟩ := D.normalization.2 t ht
  rw [density,← v,← h,← mul_pow,sqrt_sq (mul_nonneg (D.polar.v_pos t).le (D.polar.h_pos t).le),mul_comm]

theorem tensor_eq {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : D.conductivity t=D.polar.conduct t ∧
    D.horizontal t=D.fields.horizontal t ∧ D.orbit t=(1-t^2)*(D.polar.h t)^2 := by
  obtain ⟨h,c,_⟩ := D.normalization.2 t ht
  have e : D.raw.C t/D.raw.H t=D.twist t := (div_eq_iff (D.raw.posH t ht).ne').2 c.symm
  refine ⟨?_,by simp only [horizontal,e,LatitudeFields.horizontal,fields],by simp only [orbit,h]⟩
  rw [conductivity,orbit,D.density_eq ht,← h,PolarMetric.conduct]
  field_simp [(D.polar.h_pos t).ne',(D.polar.v_pos t).ne']

private theorem local_eq {f g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1)
    (h : ∀ y ∈ Ioo (-1:ℝ) 1, f y=g y) : f =ᶠ[𝓝 t] g :=
  Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun y hy => h y hy)

theorem slope_eq {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : D.slope t=D.polar.slopeAt t := by
  have ho := local_eq (f:=D.orbit) (g:=fun z => (1-z^2)*(D.polar.h z)^2) ht
    (fun z hz => (D.tensor_eq (Ioo_subset_Icc_self hz)).2.2)
  have df := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).mul
    (((D.polar.h_smooth.differentiable (by decide) t).hasDerivAt).pow 2)
  change HasDerivAt (fun z : ℝ => (1-z^2)*(D.polar.h z)^2) _ t at df
  rw [slope,ho.deriv_eq,df.deriv,D.density_eq (Ioo_subset_Icc_self ht),PolarMetric.slopeAt]
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [(D.polar.h_pos t).ne',(D.polar.v_pos t).ne']; ring

/-- Metric divergence, drift, Gauss curvature, one-form norm and normal
Einstein–Maxwell source before the change to normalized area. -/
def intrinsic (s : Scalar) (t : ℝ) :=
  -deriv (fun z => D.conductivity z*deriv s.rep z) t/D.density t +
  2*(D.conductivity t/D.density t)*D.horizontal t*deriv s.rep t +
  (-deriv D.slope t/D.density t - (D.conductivity t/D.density t)*(D.horizontal t)^2 -
    (1-t^2)*(D.B t)^2/D.raw.H t +
    deriv (fun z => D.conductivity z*D.horizontal z) t/D.density t -
    (D.Λ+(D.electric.rep t)^2+(D.magnetic.rep t)^2+D.matter.rep t))*s.rep t

theorem operator_transport (s : Scalar) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    D.polar.radiusSq*D.intrinsic s t=D.fields.operator D.polar s.rep t := by
  have hc := Ioo_subset_Icc_self ht
  have da := (local_eq (f:=fun z => D.conductivity z*deriv s.rep z)
    (g:=fun z => D.polar.conduct z*deriv s.rep z) ht
    (fun z hz => by rw [(D.tensor_eq (Ioo_subset_Icc_self hz)).1])).deriv_eq
  have dw := (local_eq (f:=fun z => D.conductivity z*D.horizontal z)
    (g:=fun z => D.polar.conduct z*D.fields.horizontal z) ht
    (fun z hz => by rw [(D.tensor_eq (Ioo_subset_Icc_self hz)).1,(D.tensor_eq (Ioo_subset_Icc_self hz)).2.1])).deriv_eq
  have dk := (local_eq ht (fun _ hz => D.slope_eq hz)).deriv_eq
  rw [intrinsic,da,dw,dk,(D.tensor_eq hc).1,(D.tensor_eq hc).2.1,D.density_eq hc,
      ← (D.normalization.2 t hc).1]
  unfold LatitudeFields.operator PolarMetric.jac
  change _ = -_ / _ + _ + (_-_-_+_-D.polar.radiusSq*
    (D.Λ+(D.electric.rep t)^2+(D.magnetic.rep t)^2+D.matter.rep t))*_
  rw [show D.fields.B=D.B from rfl]
  field_simp [(D.polar.h_pos t).ne',(D.polar.v_pos t).ne',D.polar.radiusSq_pos.ne']

theorem physical_bound (speed : Scalar) (pos : ∀ p, 0<speed.fn p)
    (stable : ∀ t ∈ Ioo (-1:ℝ) 1, 0 ≤ D.intrinsic speed t)
    (hΛ : D.Λ*(4*π*D.polar.radiusSq)<4*π) :
    let R := sqrt D.polar.radiusSq
    let area := 4*π*D.polar.radiusSq
    let M := (D.fields.fields D.polar).reduced
    let Q2 := (Flux.charge R (fun x => D.electric.rep (D.polar.heightOfArea x)))^2+
      (Flux.charge R (fun x => D.magnetic.rep (D.polar.heightOfArea x)))^2
    (8*π*Flux.totalSpin M R)^2+(4*π*Q2)^2 ≤ area^2*(1-D.Λ*area/(4*π))*
      (1-D.Λ*area/(12*π))-(2/3:ℝ)*D.Λ*area^2*Q2 := by
  apply D.fields.physical_bound D.polar speed.reg _ _ hΛ
  · intro t ht
    change 0 < speed.rep (height (sectionPoint ⟨t,ht⟩))
    rw [speed.at_point]; exact pos _
  · intro t ht
    rw [← D.operator_transport speed ht]
    exact mul_nonneg D.polar.radiusSq_pos.le (stable t ht)

end Data
end KerrNewmanAdSMOTS.SphereHorizon
