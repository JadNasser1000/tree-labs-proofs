module
public import KerrNewmanAdSMOTS.Latitude

/-! Transport of the intrinsic stability operator and physical normal fields
from the original latitude and azimuth to the area coordinate. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS
open Set Real Filter
open scoped ContDiff Topology

/-- In the original longitude the rotation form is A dz + (1-z²) B dφ.
The orthogonal longitude is φ + shift(z), with shift' = twist. -/
structure LatitudeFields where
  Λ : ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  twist : ℝ → ℝ
  a_reg : ContDiff ℝ 2 A
  b_reg : ContDiff ℝ 2 B
  twist_reg : ContDiff ℝ 2 twist
  electric : ℝ → ℝ
  magnetic : ℝ → ℝ
  matter : ℝ → ℝ
  e_cont : Continuous electric
  b_cont : Continuous magnetic
  m_cont : Continuous matter
  m_pos : ∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ matter t

namespace LatitudeFields
variable (D : LatitudeFields) (P : PolarMetric)

def horizontal (z : ℝ) := D.A z - D.twist z*(1-z^2)*D.B z
theorem horizontal_smooth : ContDiff ℝ 2 D.horizontal := D.a_reg.sub
  ((D.twist_reg.mul (contDiff_const.sub (contDiff_id.pow 2))).mul D.b_reg)

def covector (u : ℝ → ℝ) (x : ℝ) := u (P.heightOfArea x)/P.jac (P.heightOfArea x)

theorem jac_smooth : ContDiff ℝ 2 P.jac := (P.h_smooth.mul P.v_smooth).div_const _

theorem covector_smooth {u : ℝ → ℝ} (h : ContDiff ℝ 2 u) : ContDiff ℝ 2 (covector P u) :=
  (h.div (jac_smooth P) (fun z => (P.jac_pos z).ne')).comp P.heightOfArea_smooth

def fields : MeridianFields := {
  P.curved with
  Λ := D.Λ
  electric := fun x => sqrt P.radiusSq * D.electric (P.heightOfArea x)
  magnetic := fun x => sqrt P.radiusSq * D.magnetic (P.heightOfArea x)
  electric_cont := continuous_const.mul (D.e_cont.comp P.heightOfArea_smooth.continuous)
  magnetic_cont := continuous_const.mul (D.b_cont.comp P.heightOfArea_smooth.continuous)
  matter := fun x => P.radiusSq * D.matter (P.heightOfArea x)
  matter_cont := (continuous_const.mul (D.m_cont.comp P.heightOfArea_smooth.continuous)).continuousOn
  matter_nonneg := fun x hx => mul_nonneg P.radiusSq_pos.le (D.m_pos _ (P.inverse_maps.1 hx))
  w := fun x => P.radiusSq * D.B (P.heightOfArea x)/(P.h (P.heightOfArea x))^2
  w_cont := (((continuous_const.mul D.b_reg.continuous).div (P.h_smooth.continuous.pow 2)
    (fun z => pow_ne_zero _ (P.h_pos z).ne')).comp P.heightOfArea_smooth.continuous).continuousOn
  omegaX := covector P D.horizontal
  omegaX' := deriv (covector P D.horizontal)
  omega_deriv := fun x _ => ((covector_smooth P D.horizontal_smooth).differentiable (by decide) x).hasDerivAt
  omega'_cont := (show ContDiff ℝ 1 _ from (covector_smooth P D.horizontal_smooth).deriv').continuous.continuousOn }

theorem scalar_deriv {u : ℝ → ℝ} (du : Differentiable ℝ u) (x : ℝ) :
    deriv (u ∘ P.heightOfArea) x = covector P (deriv u) x := by
  exact ((du _).hasDerivAt.comp x (P.inverse_deriv x)).deriv.trans (by rfl)

theorem flux_value (u : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    P.curved.angular x * covector P u x = (fun z => P.conduct z*u z) (P.heightOfArea x) := by
  dsimp only
  rw [P.angular_native hx, ← P.conductivity]
  unfold covector
  ring

theorem flux_deriv {u : ℝ → ℝ} (hu : Differentiable ℝ u) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    deriv (fun y => P.curved.angular y*covector P u y) x =
      deriv (fun z => P.conduct z*u z) (P.heightOfArea x)/P.jac (P.heightOfArea x) := by
  have eq : (fun y => P.curved.angular y*covector P u y) =ᶠ[𝓝 x]
      ((fun z => P.conduct z*u z) ∘ P.heightOfArea) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun _ hy => flux_value P u (Ioo_subset_Icc_self hy))
  have hc : ContDiff ℝ 2 P.conduct :=
    ((contDiff_const.sub (contDiff_id.pow 2)).mul P.h_smooth).div P.v_smooth (fun z => (P.v_pos z).ne')
  exact eq.deriv_eq.trans (scalar_deriv P ((hc.differentiable (by decide)).mul hu) x)

/-- R² times the intrinsic past-null stability operator in the original
latitude, with the Laplacian and divergence in divergence form. -/
def operator (ψ : ℝ → ℝ) (z : ℝ) :=
  -deriv (fun t => P.conduct t * deriv ψ t) z/P.jac z +
    2*(P.conduct z/P.jac z)*D.horizontal z*deriv ψ z +
    (P.radiusSq*(-deriv P.slopeAt z/(P.v z*P.h z)) -
      (P.conduct z/P.jac z)*(D.horizontal z)^2 -
      P.radiusSq*(1-z^2)*(D.B z)^2/(P.h z)^2 +
      deriv (fun t => P.conduct t * D.horizontal t) z/P.jac z -
      P.radiusSq*(D.Λ+(D.electric z)^2+(D.magnetic z)^2+D.matter z))*ψ z

theorem operator_eq {ψ : ℝ → ℝ} (hs : ContDiff ℝ 2 ψ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (D.fields P).reduced.redOp (ψ ∘ P.heightOfArea) (deriv (ψ ∘ P.heightOfArea))
      (deriv (deriv (ψ ∘ P.heightOfArea))) x = D.operator P ψ (P.heightOfArea x) := by
  let M := (D.fields P).reduced
  let s := ψ ∘ P.heightOfArea
  let z := P.heightOfArea x
  have hclosed := Ioo_subset_Icc_self hx
  have ds : ContDiff ℝ 2 s := hs.comp P.heightOfArea_smooth
  have dds : ContDiff ℝ 1 (deriv s) := ds.deriv'
  have dψ : ContDiff ℝ 1 (deriv ψ) := hs.deriv'
  have de : deriv s = covector P (deriv ψ) := funext (scalar_deriv P (hs.differentiable (by decide)))
  have lap := (M.hasDerivAt_flux hclosed ((dds.differentiable (by decide) x).hasDerivAt)).deriv
  have div := (M.hasDerivAt_div_omega hclosed).deriv
  have lap' : M.f' x * deriv s x + M.f x * deriv (deriv s) x =
      deriv (fun t => P.conduct t*deriv ψ t) z/P.jac z := by
    rw [← lap]
    change deriv (fun y => P.curved.angular y*deriv s y) x=_
    rw [de]; exact flux_deriv P (dψ.differentiable (by decide)) hx
  have div' : M.f' x*M.ωx x+M.f x*M.ωx' x=deriv (fun t => P.conduct t*D.horizontal t) z/P.jac z :=
    div.symm.trans (flux_deriv P (D.horizontal_smooth.differentiable (by decide)) hx)
  have az : M.f x*(M.w x)^2=P.radiusSq*(1-z^2)*(D.B z)^2/(P.h z)^2 := by
    change P.curved.angular x*(P.radiusSq*D.B z/(P.h z)^2)^2=_
    rw [P.angular_native hclosed]
    change ((1-z^2)*(P.h z)^2/P.radiusSq)*_=_
    field_simp [(P.h_pos z).ne',P.radiusSq_pos.ne']
  have fl : M.f x*M.ωx x = P.conduct z*D.horizontal z := flux_value P D.horizontal hclosed
  have cur : -(1/2:ℝ)*M.f'' x=P.radiusSq*(-deriv P.slopeAt z/(P.v z*P.h z)) := by
    convert P.curvature_native x hclosed using 1; dsimp [M,fields,MeridianFields.reduced]; ring
  change M.redOp s (deriv s) (deriv (deriv s)) x=_
  unfold ReducedData.redOp ReducedData.potential
  rw [lap',div',az,cur,show M.f x*M.ωx x^2=(M.f x*M.ωx x)*M.ωx x by ring,
    show 2*M.f x*M.ωx x=2*(M.f x*M.ωx x) by ring,fl,de]
  change -_ + 2*_* (deriv ψ z/P.jac z) + (_-_* (D.horizontal z/P.jac z)-_+_+
    (-D.Λ*P.radiusSq)-((sqrt P.radiusSq*D.electric z)^2+(sqrt P.radiusSq*D.magnetic z)^2)-
    P.radiusSq*D.matter z)*ψ z=_
  unfold operator
  dsimp only [z]
  rw [mul_pow,mul_pow,Real.sq_sqrt P.radiusSq_pos.le]
  ring

/-- A positive stable speed in the latitude chart supplies all reduced
stability data. No canonical supersolution is part of the input. -/
def stable {ψ : ℝ → ℝ} (reg : ContDiff ℝ 2 ψ)
    (pos : ∀ z ∈ Icc (-1:ℝ) 1, 0 < ψ z)
    (variation : ∀ z ∈ Ioo (-1:ℝ) 1, 0 ≤ D.operator P ψ z) : StableReducedData := by
  let s := ψ ∘ P.heightOfArea
  have ds : ContDiff ℝ 2 s := reg.comp P.heightOfArea_smooth
  have dds : ContDiff ℝ 1 (deriv s) := ds.deriv'
  exact { (D.fields P).reduced with
    lam := 0, hlam := le_rfl, φ := s, φ' := deriv s, φ'' := deriv (deriv s)
    hφ_pos := fun _ hx => pos _ (P.inverse_maps.1 hx)
    hφ_deriv := fun x _ => (ds.differentiable (by decide) x).hasDerivAt
    hφ'_deriv := fun x _ => (dds.differentiable (by decide) x).hasDerivAt
    hφ''_cont := (show ContDiff ℝ 0 _ from dds.deriv').continuous.continuousOn
    hsuper := fun x hx => by
      rw [zero_mul,D.operator_eq P reg hx]; exact variation _ (P.inverse_maps.2 hx) }

theorem physical_bound {ψ : ℝ → ℝ} (reg : ContDiff ℝ 2 ψ)
    (pos : ∀ z ∈ Icc (-1:ℝ) 1, 0 < ψ z)
    (variation : ∀ z ∈ Ioo (-1:ℝ) 1, 0 ≤ D.operator P ψ z)
    (hΛ : D.Λ*(4*π*P.radiusSq)<4*π) :
    let R := sqrt P.radiusSq
    let area := 4*π*P.radiusSq
    let M := (D.fields P).reduced
    let Q2 := (Flux.charge R (fun x => D.electric (P.heightOfArea x)))^2+
      (Flux.charge R (fun x => D.magnetic (P.heightOfArea x)))^2
    (8*π*Flux.totalSpin M R)^2 + (4*π*Q2)^2 ≤ area^2*(1-D.Λ*area/(4*π))*
      (1-D.Λ*area/(12*π))-(2/3:ℝ)*D.Λ*area^2*Q2 := by
  have hr := sqrt_pos.mpr P.radiusSq_pos
  have sq := sq_sqrt P.radiusSq_pos.le
  let M := D.stable P reg pos variation
  have h := Flux.reduced_flux_inequality M _ D.Λ hr (sq.symm ▸ hΛ) (by rw [sq]; rfl)
  have e : (fun x => M.ψE' x/sqrt P.radiusSq) = fun x => D.electric (P.heightOfArea x) := by
    funext x; change sqrt P.radiusSq * _ / sqrt P.radiusSq = _; field_simp
  have b : (fun x => M.ψB' x/sqrt P.radiusSq) = fun x => D.magnetic (P.heightOfArea x) := by
    funext x; change sqrt P.radiusSq * _ / sqrt P.radiusSq = _; field_simp
  dsimp only at h ⊢
  rw [sq,e,b] at h
  exact h

end LatitudeFields
end KerrNewmanAdSMOTS
