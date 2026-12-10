module
public import KerrNewmanAdSMOTS.StereographicForm
public import KerrNewmanAdSMOTS.SphereFields

/-! An invariant metric and one-form on the standard sphere, furnished in its
two ordinary stereographic charts. The tensor pullback on their overlap
determines every coefficient of the latitude representation. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereAtlas
open Set Real PoleTensors StereographicMetric
open scoped ContDiff

def inversion (p : Plane) : Plane := (p.1/(p.1^2+p.2^2),p.2/(p.1^2+p.2^2))
def reflected (r : ℝ) (v : Plane) : Plane := (-v.1/r^2,v.2/r^2)

theorem inversion_at {r : ℝ} (hr : 0<r) :
    inversion (ray r)=ray r⁻¹ ∧ ∀ v : Plane, fderiv ℝ inversion (ray r) v=reflected r v := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx := X.hasFDerivAt (x:=ray r)
  have hy := Y.hasFDerivAt (x:=ray r)
  have hd := (hx.mul hx).add (hy.mul hy)
  have ne : X (ray r)*X (ray r)+Y (ray r)*Y (ray r)≠0 := by simpa [X,Y,ray] using mul_ne_zero hr.ne' hr.ne'
  have hi := (hasDerivAt_inv ne).hasFDerivAt.comp (ray r) hd
  have d := (hx.mul hi).prodMk (hy.mul hi)
  have eq : inversion = (fun p => (X p/(X p*X p+Y p*Y p),Y p/(X p*X p+Y p*Y p))) := by
    funext p; simp [inversion,X,Y,pow_two]
  constructor
  · ext <;> simp [inversion,ray]; field_simp
  · intro v; rw [eq]
    simp only [div_eq_mul_inv]
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply] at d
    rw [d.fderiv]
    ext <;> simp [reflected,X,Y,ray,pow_two] <;> field_simp; ring

structure Metric where
  north : Disk
  south : Disk
  nsign : north.a=1
  ssign : south.a= -1
  overlap : ∀ p : Plane, p≠0 → ∀ v w, south.q p v w =
    north.q (inversion p) (fderiv ℝ inversion p v) (fderiv ℝ inversion p w)

def rAt (t : ℝ) := sqrt (radSq 1 t)
def E (M : Metric) (t : ℝ) := (1+(rAt t)^2)^2*M.north.q (ray (rAt t)) ex ex/4
def H (M : Metric) (t : ℝ) := (1+(rAt t)^2)^2*M.north.q (ray (rAt t)) ey ey/4
def C (M : Metric) (t : ℝ) := -(1+(rAt t)^2)^4*M.north.q (ray (rAt t)) ex ey/(16*(rAt t)^2)

theorem disk_radii {r : ℝ} (hr : 0<r) :
    rAt (ht 1 r)=r ∧ rAt (ht (-1) r)=r⁻¹ := by
  have h : 0<1+r^2 := by positivity
  have a : 1+ht 1 r=2/(1+r^2) := by unfold ht; field_simp; ring
  have b : 1+ht (-1) r=2*r^2/(1+r^2) := by unfold ht; field_simp; ring
  have ra : radSq 1 (ht 1 r)=r^2 := by
    simp only [radSq,one_mul,a]; unfold ht; field_simp; ring
  have rb : radSq 1 (ht (-1) r)=(r⁻¹)^2 := by
    simp only [radSq,one_mul,b]; unfold ht; field_simp; ring
  exact ⟨by rw [rAt,ra,sqrt_sq hr.le],by rw [rAt,rb,sqrt_sq (inv_nonneg.mpr hr.le)]⟩

theorem change_basis {r : ℝ} (hr : 0<r) :
    fderiv ℝ inversion (ray r) ex=(-(r^2)⁻¹) • ex ∧
    fderiv ℝ inversion (ray r) ey=(r^2)⁻¹ • ey := by
  rw [(inversion_at hr).2,(inversion_at hr).2]
  constructor <;> ext <;> simp [ex,ey,reflected,div_eq_mul_inv]

theorem represents (M : Metric) :
    Represents M.north (E M) (H M) (C M) ∧ Represents M.south (E M) (H M) (C M) := by
  constructor
  · constructor <;> intro r hr <;> simp only [E,H,C,M.nsign,(disk_radii hr).1] <;> field_simp
  · have change (r : ℝ) (hr : 0<r) (v w : Plane) := M.overlap (ray r) (by simp [ray,hr.ne']) v w
    constructor
    · intro r hr
      rw [M.ssign,E,(disk_radii hr).2,change r hr,(inversion_at hr).1,(change_basis hr).1]
      simp only [map_smul,smul_apply,smul_eq_mul]
      field_simp; ring
    · intro r hr
      rw [M.ssign,H,(disk_radii hr).2,change r hr,(inversion_at hr).1,(change_basis hr).2]
      simp only [map_smul,smul_apply,smul_eq_mul]
      field_simp; ring
    · intro r hr
      rw [M.ssign,C,(disk_radii hr).2,change r hr,(inversion_at hr).1,(change_basis hr).1,(change_basis hr).2]
      simp only [map_smul,smul_apply,smul_eq_mul]
      field_simp; ring

theorem determinant (D : Disk) (p : Plane) :
    0 < D.q p ex ex * D.q p ey ey - (D.q p ex ey)^2 := by
  let c := D.q p ex ey / D.q p ey ey
  have yy := D.positive p ey (by simp [ey])
  have ne : ex-c • ey ≠ 0 := by
    intro eq; have f := congrArg Prod.fst eq; simp [ex,ey] at f
  have hp := D.positive p _ ne
  simp only [map_sub,map_smul,sub_apply,smul_apply,
    smul_eq_mul,D.symmetric p ey ex] at hp
  dsimp [c] at hp
  field_simp [yy.ne'] at hp
  nlinarith only [hp,yy,mul_pos yy yy]

theorem metric_geometry (M : Metric) :
    ∃ R : PolarGauge.Raw, EqOn R.E (E M) interior ∧ EqOn R.H (H M) interior ∧ EqOn R.C (C M) interior := by
  apply global_metric M.north M.south M.nsign M.ssign _ _ _ (represents M).1 (represents M).2
  · intro t _
    exact div_pos (mul_pos (by positivity) (M.north.positive _ ey (by simp [ey]))) (by norm_num)
  · intro t ht'
    have hr : 0<rAt t := sqrt_pos.mpr (div_pos (by linarith [ht'.2]) (by linarith [ht'.1]) :
      0 < (1-1*t)/(1+1*t))
    have st : (rAt t)^2=(1-t)/(1+t) := by
      simpa [rAt,radSq] using sq_sqrt (le_of_lt (show 0 < (1-t)/(1+t) from
        div_pos (by linarith [ht'.2]) (by linarith [ht'.1])))
    have rel : (1-t^2)*(1+(rAt t)^2)^2=4*(rAt t)^2 := by
      rw [st]; field_simp [show 1+t≠0 by linarith [ht'.1]]; ring
    have aux : (1-t^2)*C M t = -(1+(rAt t)^2)^2*M.north.q (ray (rAt t)) ex ey/4 := by
      calc
        _ = -((1-t^2)*(1+(rAt t)^2)^2)*(1+(rAt t)^2)^2*M.north.q (ray (rAt t)) ex ey/(16*(rAt t)^2) := by unfold C; ring
        _ = _ := by rw [rel]; field_simp; ring
    rw [← mul_pow,aux]; unfold E H
    have factor : 0 < ((1+(rAt t)^2)^2/4)^2 := by positivity
    convert mul_pos factor (determinant M.north (ray (rAt t))) using 1; ring

structure OneForm (M : Metric) where
  north : Plane → Form
  south : Plane → Form
  nreg : ContDiff ℝ ∞ north
  sreg : ContDiff ℝ ∞ south
  ninv : ∀ c s, c^2+s^2=1 → ∀ p v, north (rotate c s p) (rotate c s v)=north p v
  sinv : ∀ c s, c^2+s^2=1 → ∀ p v, south (rotate c s p) (rotate c s v)=south p v
  overlap : ∀ p : Plane, p≠0 → ∀ v, south p v = north (inversion p) (fderiv ℝ inversion p v)

def radial {M} (F : OneForm M) (t : ℝ) := -(1+(rAt t)^2)^2*F.north (ray (rAt t)) ex/(4*rAt t)
def azimuth {M} (F : OneForm M) (t : ℝ) := (1+(rAt t)^2)^2*F.north (ray (rAt t)) ey/(4*rAt t)

theorem form_geometry (M : Metric) (F : OneForm M) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
      EqOn u (radial F) interior ∧ EqOn v (azimuth F) interior := by
  apply StereographicForm.global_coeff M.north M.south M.nsign M.ssign
  · refine ⟨F.north,F.nreg,F.ninv,?_,?_⟩ <;> intro r hr <;>
      simp only [M.nsign,radial,azimuth,(disk_radii hr).1,map_smul,smul_eq_mul] <;> field_simp
  · have change (r : ℝ) (hr : 0<r) (v : Plane) := F.overlap (ray r) (by simp [ray,hr.ne']) v
    refine ⟨F.south,F.sreg,F.sinv,?_,?_⟩
    · intro r hr
      rw [M.ssign,radial,(disk_radii hr).2,change r hr,(inversion_at hr).1,(change_basis hr).1,map_smul,smul_eq_mul]
      field_simp; ring
    · intro r hr
      rw [M.ssign,azimuth,(disk_radii hr).2,map_smul,smul_eq_mul,change r hr,(inversion_at hr).1,(change_basis hr).2,
        map_smul,smul_eq_mul]
      field_simp; ring

end KerrNewmanAdSMOTS.SphereAtlas
