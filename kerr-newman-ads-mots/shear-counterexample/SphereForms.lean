import SphereData
import RealCurvature
import HemisphereArea

/-! Null second fundamental forms, normal connection, Maxwell components and
the Einstein component `G(k,ℓ)` of the two-chart spacetime on the initial
two-sphere `{t = 0, s = 0}`, all computed from the Levi-Civita connection
`lcF (gF n) (vF n)` and the Ricci tensor `ricciF (gF n) (vF n)` of the chart
metric. -/
noncomputable section
namespace Treelabs.SphereForms
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.SeedSignature Treelabs.SeedGeometry Treelabs.Curvature
open Treelabs.SeedCharts Treelabs.SeedTime Treelabs.RealTime Treelabs.EvolutionProgram
open Treelabs.TimeEvolution Treelabs.PlaneField Treelabs.Atlas Treelabs.SphereData Filter
open Treelabs.RealChart (axisR)
open scoped Topology
set_option maxHeartbeats 2000000

/-! ### Index conventions -/
/-- The time index. -/
def tI : Index := 0
/-- The radial (collar) index. -/
def sI : Index := 1
/-- The two indices tangent to the sphere. -/
def tg (a : I) : Index := a.succ.succ
theorem sum4 (f : Index → ℂ) : ∑ μ, f μ = f tI + f sI + f (tg 0) + f (tg 1) := by
  rw [Fin.sum_univ_four]; rfl

def r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
theorem r2_sq : r2*r2 = 2 := by
  unfold r2
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]; norm_num
theorem r2_ne : r2 ≠ 0 := by
  intro h; have e := r2_sq; rw [h] at e; norm_num at e

/-- Outgoing future null normal `k = (∂_t + ∂_s)/√2` (contravariant components). -/
def kup : Index → ℂ := Fin.cases (1/r2) (Fin.cases (1/r2) (fun _ => 0))
/-- Ingoing future null normal `ℓ = (∂_t − ∂_s)/√2` (contravariant components). -/
def lup : Index → ℂ := Fin.cases (1/r2) (Fin.cases (-(1/r2)) (fun _ => 0))
theorem kup_t : kup tI = 1/r2 := rfl
theorem kup_s : kup sI = 1/r2 := rfl
theorem kup_a (a : I) : kup (tg a) = 0 := rfl
theorem lup_t : lup tI = 1/r2 := rfl
theorem lup_s : lup sI = -(1/r2) := rfl
theorem lup_a (a : I) : lup (tg a) = 0 := rfl

/-! ### Geometric quantities of the chart metric -/
/-- Index lowering with the chart metric. -/
def lower (n : Bool) (p : RealEvent) (v : Index → ℂ) (μ : Index) : ℂ := ∑ ν, gF n μ ν p*v ν
/-- The metric pairing `g(v,w)`. -/
def inner (n : Bool) (p : RealEvent) (v w : Index → ℂ) : ℂ := ∑ μ, lower n p v μ*w μ
/-- Null second fundamental form of a coordinate sphere along the normal `v`:
`χ_{ac} = g(∇_a v, ∂_c) = −v_μ Γ^μ_{ac}`. -/
def nullForm (n : Bool) (v : Index → ℂ) (p : RealEvent) (a c : I) : ℂ :=
  -∑ μ, lower n p v μ*lcF (gF n) (vF n) (tg a) μ (tg c) p
/-- Normal connection one-form `ω_a = −ℓ_μ Γ^μ_{aν} k^ν = −g(∇_a k, ℓ)`. -/
def connection (n : Bool) (p : RealEvent) (a : I) : ℂ :=
  -∑ μ, ∑ ν, lower n p lup μ*lcF (gF n) (vF n) (tg a) μ ν p*kup ν
/-- The metric induced on the sphere, in the stereographic coordinate `y`. -/
def induced (n : Bool) (y : I → ℝ) : Tensor := fun a c => gF n (tg a) (tg c) (cen y)
/-- The Maxwell two-form evaluated on two vectors. -/
def fieldOn (n : Bool) (p : RealEvent) (v w : Index → ℂ) : ℂ := ∑ μ, ∑ ν, FF n μ ν p*v μ*w ν
/-- The Ricci tensor of the chart metric evaluated on two vectors. -/
def ricOn (n : Bool) (p : RealEvent) (v w : Index → ℂ) : ℂ :=
  ∑ μ, ∑ ν, ricciF (gF n) (vF n) μ ν p*v μ*w ν
/-- The scalar curvature of the chart metric. -/
def scalar4 (n : Bool) (p : RealEvent) : ℂ := ∑ μ, ∑ ν, vF n μ ν p*ricciF (gF n) (vF n) μ ν p
/-- The Einstein tensor `G = Ric − ½ R g` evaluated on two vectors. -/
def einsteinOn (n : Bool) (p : RealEvent) (v w : Index → ℂ) : ℂ :=
  ricOn n p v w-scalar4 n p/2*inner n p v w

/-! ### Metric components on the sphere -/
theorem g_tt (n : Bool) (p : RealEvent) : gF n tI tI p = -1 := rfl
theorem g_ts (n : Bool) (p : RealEvent) : gF n tI sI p = 0 := rfl
theorem g_st (n : Bool) (p : RealEvent) : gF n sI tI p = 0 := rfl
theorem g_ta (n : Bool) (p : RealEvent) (a : I) : gF n tI (tg a) p = 0 := rfl
theorem g_at (n : Bool) (p : RealEvent) (a : I) : gF n (tg a) tI p = 0 := rfl
theorem g_ss (n : Bool) (y : I → ℝ) : gF n sI sI (cen y) = 1 := metric_radial_cen n y
theorem g_sa (n : Bool) (y : I → ℝ) (a : I) : gF n sI (tg a) (cen y) = 0 := (metric_mixed n y a).1
theorem g_as (n : Bool) (y : I → ℝ) (a : I) : gF n (tg a) sI (cen y) = 0 := (metric_mixed n y a).2
theorem g_ac (n : Bool) (y : I → ℝ) (a c : I) : gF n (tg a) (tg c) (cen y) = h (embed y) a c :=
  metric_angular n y a c
theorem v_tt (n : Bool) (p : RealEvent) : vF n tI tI p = -1 := rfl
theorem v_ts (n : Bool) (p : RealEvent) : vF n tI sI p = 0 := rfl
theorem v_st (n : Bool) (p : RealEvent) : vF n sI tI p = 0 := rfl
theorem v_ta (n : Bool) (p : RealEvent) (a : I) : vF n tI (tg a) p = 0 := rfl
theorem v_at (n : Bool) (p : RealEvent) (a : I) : vF n (tg a) tI p = 0 := rfl
theorem v_ss (n : Bool) (y : I → ℝ) : vF n sI sI (cen y) = 1 := inv_radial n y
theorem v_sa (n : Bool) (y : I → ℝ) (a : I) : vF n sI (tg a) (cen y) = 0 := (inv_mixed n y a).1
theorem v_as (n : Bool) (y : I → ℝ) (a : I) : vF n (tg a) sI (cen y) = 0 := (inv_mixed n y a).2
theorem v_ac (n : Bool) (y : I → ℝ) (a c : I) :
    vF n (tg a) (tg c) (cen y) = inverse (h (embed y)) a c := inv_angular n y a c

theorem h_val (z : Nagumo.Point) (a c : I) : h z a c = 4/(b z)^2*ident a c := rfl
theorem inv_val (z : Nagumo.Point) (hb : b z ≠ 0) (a c : I) :
    inverse (h z) a c = (b z)^2/4*ident a c := by
  have hd : det (h z) = (4/(b z)^2)^2 := regular_seed_determinant z
  fin_cases a <;> fin_cases c <;> simp [inverse,hd,h_val,ident] <;> field_simp

/-! ### Derivatives of the metric components on the sphere -/
theorem pd_const (μ : Index) (c : ℂ) (p : RealEvent) : pd μ (fun _ => c) p = 0 := by
  simp [pd]
theorem pd_g_t (n : Bool) (μ ν : Index) (p : RealEvent) : pd μ (gF n tI ν) p = 0 := by
  refine Fin.cases ?_ (fun j => ?_) ν
  · exact pd_const μ (-1) p
  · exact pd_const μ 0 p
theorem pd_g_t2 (n : Bool) (μ ν : Index) (p : RealEvent) : pd μ (gF n ν tI) p = 0 := by
  refine Fin.cases ?_ (fun j => ?_) ν
  · exact pd_const μ (-1) p
  · exact pd_const μ 0 p
theorem pd_g_ss (n : Bool) (y : I → ℝ) (μ : Index) : pd μ (gF n sI sI) (cen y) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) μ
  · exact pd_time_cen n y 0 0
  · exact pd_space_radial n y j
theorem pd_g_sa (n : Bool) (y : I → ℝ) (μ : Index) (a : I) : pd μ (gF n sI (tg a)) (cen y) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) μ
  · exact pd_time_cen n y 0 a.succ
  · exact (pd_space_mixed n y j a).1
theorem pd_g_as (n : Bool) (y : I → ℝ) (μ : Index) (a : I) : pd μ (gF n (tg a) sI) (cen y) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) μ
  · exact pd_time_cen n y a.succ 0
  · exact (pd_space_mixed n y j a).2
theorem pd_t_ac (n : Bool) (y : I → ℝ) (a c : I) : pd tI (gF n (tg a) (tg c)) (cen y) = 0 :=
  pd_time_cen n y a.succ c.succ
theorem pd_s_ac (n : Bool) (y : I → ℝ) (a c : I) :
    pd sI (gF n (tg a) (tg c)) (cen y) = 2*areaSecond n (embed y) a c := pd_radial_angular n y a c

theorem lc_apply (g v : FMat) (j i k : Index) (p : RealEvent) :
    lcF g v j i k p = ∑ a, v i a p*(1/2*(pd j (g a k) p+pd k (g a j) p-pd a (g j k) p)) := by
  simp [lcF,kc,Finset.sum_apply]

/-! ### Christoffel symbols with two tangential lower indices -/
theorem gamma_t (n : Bool) (y : I → ℝ) (a c : I) :
    lcF (gF n) (vF n) (tg a) tI (tg c) (cen y) = 0 := by
  rw [lc_apply,sum4]
  simp only [v_tt,v_ts,v_ta,pd_g_t,pd_t_ac]
  ring
theorem gamma_s (n : Bool) (y : I → ℝ) (a c : I) :
    lcF (gF n) (vF n) (tg a) sI (tg c) (cen y) = -areaSecond n (embed y) a c := by
  rw [lc_apply,sum4]
  simp only [v_st,v_ss,v_sa,pd_g_sa,pd_s_ac]
  ring

/-! ### The null normals -/
theorem lower_k (n : Bool) (y : I → ℝ) :
    lower n (cen y) kup tI = -(1/r2) ∧ lower n (cen y) kup sI = 1/r2 ∧
    ∀ a, lower n (cen y) kup (tg a) = 0 := by
  refine ⟨?_,?_,fun a => ?_⟩ <;> rw [lower,sum4] <;>
    simp only [g_tt,g_ts,g_ta,g_st,g_ss,g_sa,g_at,g_as,kup_t,kup_s,kup_a] <;> ring
theorem lower_l (n : Bool) (y : I → ℝ) :
    lower n (cen y) lup tI = -(1/r2) ∧ lower n (cen y) lup sI = -(1/r2) ∧
    ∀ a, lower n (cen y) lup (tg a) = 0 := by
  refine ⟨?_,?_,fun a => ?_⟩ <;> rw [lower,sum4] <;>
    simp only [g_tt,g_ts,g_ta,g_st,g_ss,g_sa,g_at,g_as,lup_t,lup_s,lup_a] <;> ring

/-- `k` and `ℓ` are null, normalised by `g(k,ℓ) = −1`, and normal to the sphere. -/
theorem null_normals (n : Bool) (y : I → ℝ) :
    inner n (cen y) kup kup = 0 ∧ inner n (cen y) lup lup = 0 ∧ inner n (cen y) kup lup = -1 ∧
    (∀ a, lower n (cen y) kup (tg a) = 0) ∧ (∀ a, lower n (cen y) lup (tg a) = 0) := by
  obtain ⟨k0,k1,k2⟩ := lower_k n y
  obtain ⟨l0,l1,l2⟩ := lower_l n y
  have e : r2*r2 = 2 := r2_sq
  have hr := r2_ne
  have e2 : (1/r2)*(1/r2) = 1/2 := by field_simp; linear_combination (-1:ℂ)*e
  refine ⟨?_,?_,?_,k2,l2⟩ <;> rw [inner,sum4] <;>
    simp only [k0,k1,k2,l0,l1,l2,kup_t,kup_s,kup_a,lup_t,lup_s,lup_a]
  · ring
  · ring
  · linear_combination (-2:ℂ)*e2

/-! ### Null second fundamental forms and normal connection -/
/-- The outgoing null second fundamental form of the sphere is the prescribed shear tensor. -/
theorem outgoing_form (n : Bool) (y : I → ℝ) (a c : I) :
    nullForm n kup (cen y) a c = shear true (embed y) a c := by
  obtain ⟨k0,k1,k2⟩ := lower_k n y
  have hA : areaSecond n (embed y) a c = r2*shear true (embed y) a c := areaSecond_shear n (embed y) a c
  have hr := r2_ne
  rw [nullForm,sum4]
  simp only [k0,k1,k2,gamma_t,gamma_s,hA]
  field_simp; ring
/-- Time symmetry: the ingoing null second fundamental form is minus the outgoing one. -/
theorem ingoing_form (n : Bool) (y : I → ℝ) (a c : I) :
    nullForm n lup (cen y) a c = -shear true (embed y) a c := by
  obtain ⟨l0,l1,l2⟩ := lower_l n y
  have hA : areaSecond n (embed y) a c = r2*shear true (embed y) a c := areaSecond_shear n (embed y) a c
  have hr := r2_ne
  rw [nullForm,sum4]
  simp only [l0,l1,l2,gamma_t,gamma_s,hA]
  field_simp; ring

theorem gamma_normal (n : Bool) (y : I → ℝ) (a : I) :
    lcF (gF n) (vF n) (tg a) tI tI (cen y) = 0 ∧ lcF (gF n) (vF n) (tg a) tI sI (cen y) = 0 ∧
    lcF (gF n) (vF n) (tg a) sI tI (cen y) = 0 ∧ lcF (gF n) (vF n) (tg a) sI sI (cen y) = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [lc_apply,sum4] <;>
    simp only [v_tt,v_ts,v_ta,v_st,v_ss,v_sa,pd_g_t,pd_g_t2,pd_g_ss,pd_g_sa,pd_g_as] <;> ring

/-- The normal connection one-form of the sphere vanishes. -/
theorem connection_zero (n : Bool) (y : I → ℝ) (a : I) : connection n (cen y) a = 0 := by
  obtain ⟨l0,l1,l2⟩ := lower_l n y
  obtain ⟨c1,c2,c3,c4⟩ := gamma_normal n y a
  rw [connection]
  simp only [sum4,l0,l1,l2,c1,c2,c3,c4,kup_t,kup_s,kup_a]
  ring

/-! ### The Maxwell field on the sphere -/
theorem temporal_cen (n : Bool) (y : I → ℝ) :
    temporal4 (st n) 0 (cen y) = -2 ∧ ∀ a : I, temporal4 (st n) a.succ (cen y) = 0 := by
  have e0 : st n (.electric 0) (cen y) = 4/(b (embed y))^2*2 := (electric_cen n y).1
  have e1 : st n (.electric 1) (cen y) = 0 := (electric_cen n y).2 0
  have e2 : st n (.electric 2) (cen y) = 0 := (electric_cen n y).2 1
  have iv : st n .invVolume (cen y) = (4/(b (embed y))^2)⁻¹ := (volume_cen n y).2
  have hb := center_data y
  constructor
  · have m : st n (.metric 0 0) (cen y) = 1 := metric_radial_cen n y
    change -(st n .invVolume (cen y)*(st n (.metric 0 0) (cen y)*st n (.electric 0) (cen y)+
      st n (.metric 0 1) (cen y)*st n (.electric 1) (cen y)+
      st n (.metric 0 2) (cen y)*st n (.electric 2) (cen y))) = -2
    rw [e0,e1,e2,iv,m]; field_simp; ring
  · intro a
    have m : st n (.metric a.succ 0) (cen y) = 0 := (metric_mixed n y a).2
    change -(st n .invVolume (cen y)*(st n (.metric a.succ 0) (cen y)*st n (.electric 0) (cen y)+
      st n (.metric a.succ 1) (cen y)*st n (.electric 1) (cen y)+
      st n (.metric a.succ 2) (cen y)*st n (.electric 2) (cen y))) = 0
    rw [e1,e2,m]; ring

theorem F_tt (n : Bool) (p : RealEvent) : FF n tI tI p = 0 := rfl
theorem F_ts (n : Bool) (y : I → ℝ) : FF n tI sI (cen y) = -2 := (temporal_cen n y).1
theorem F_st (n : Bool) (y : I → ℝ) : FF n sI tI (cen y) = 2 := by
  change -(temporal4 (st n) 0 (cen y)) = 2
  rw [(temporal_cen n y).1]; ring
theorem F_ta (n : Bool) (y : I → ℝ) (a : I) : FF n tI (tg a) (cen y) = 0 := (temporal_cen n y).2 a
theorem F_at (n : Bool) (y : I → ℝ) (a : I) : FF n (tg a) tI (cen y) = 0 := by
  change -(temporal4 (st n) a.succ (cen y)) = 0
  rw [(temporal_cen n y).2 a]; ring
theorem F_ss (n : Bool) (y : I → ℝ) : FF n sI sI (cen y) = 0 := magnetic_cen n y 0 0
theorem F_sa (n : Bool) (y : I → ℝ) (a : I) : FF n sI (tg a) (cen y) = 0 := magnetic_cen n y 0 a.succ
theorem F_as (n : Bool) (y : I → ℝ) (a : I) : FF n (tg a) sI (cen y) = 0 := magnetic_cen n y a.succ 0
theorem F_ac (n : Bool) (y : I → ℝ) (a c : I) : FF n (tg a) (tg c) (cen y) = 0 :=
  magnetic_cen n y a.succ c.succ

/-- The normal electric field `E⊥ = F(k,ℓ)` equals 2 at every point of the sphere. -/
theorem electric_normal (n : Bool) (y : I → ℝ) : fieldOn n (cen y) kup lup = 2 := by
  have e : r2*r2 = 2 := r2_sq
  have hr := r2_ne
  have e2 : (1/r2)*(1/r2) = 1/2 := by field_simp; linear_combination (-1:ℂ)*e
  rw [fieldOn]
  simp only [sum4,F_tt,F_ts,F_st,F_ta,F_at,F_ss,F_sa,F_as,F_ac,kup_t,kup_s,kup_a,lup_t,lup_s,lup_a]
  linear_combination (4:ℂ)*e2

/-! ### Maxwell stress and the Einstein component `G(k,ℓ)` -/
theorem pair_apply (v F : FMat) (i j : Index) (p : RealEvent) :
    pairF v F i j p = ∑ a, ∑ c, v a c p*F i a p*F j c p := by
  simp [pairF,Finset.sum_apply]
theorem stress_apply (g v F : FMat) (i j : Index) (p : RealEvent) :
    stressF g v F i j p = 2*pairF v F i j p-1/2*g i j p*(∑ a, ∑ c, v a c p*pairF v F a c p) := by
  simp [stressF,kc,Finset.sum_apply]

theorem pair_cen (n : Bool) (y : I → ℝ) :
    pairF (vF n) (FF n) tI tI (cen y) = 4 ∧ pairF (vF n) (FF n) sI sI (cen y) = -4 ∧
    pairF (vF n) (FF n) tI sI (cen y) = 0 ∧ pairF (vF n) (FF n) sI tI (cen y) = 0 ∧
    (∀ a, pairF (vF n) (FF n) tI (tg a) (cen y) = 0 ∧ pairF (vF n) (FF n) (tg a) tI (cen y) = 0 ∧
      pairF (vF n) (FF n) sI (tg a) (cen y) = 0 ∧ pairF (vF n) (FF n) (tg a) sI (cen y) = 0) ∧
    ∀ a c, pairF (vF n) (FF n) (tg a) (tg c) (cen y) = 0 := by
  refine ⟨?_,?_,?_,?_,fun a => ⟨?_,?_,?_,?_⟩,fun a c => ?_⟩ <;> rw [pair_apply] <;>
    simp only [sum4,v_tt,v_ts,v_ta,v_st,v_ss,v_sa,v_at,v_as,
      F_tt,F_ts,F_st,F_ta,F_at,F_ss,F_sa,F_as,F_ac] <;> ring

theorem pair_trace (n : Bool) (y : I → ℝ) :
    (∑ a, ∑ c, vF n a c (cen y)*pairF (vF n) (FF n) a c (cen y)) = -8 := by
  obtain ⟨p1,p2,p3,p4,p5,p6⟩ := pair_cen n y
  simp only [sum4,v_tt,v_ts,v_ta,v_st,v_ss,v_sa,v_at,v_as,p1,p2,p3,p4,p5,p6]
  ring

/-- The Ricci tensor on the sphere, from the Einstein equations of the chart. -/
theorem ricci_cen (n : Bool) (y : I → ℝ) (hv : Electrovac n (cen y)) (i j : Index) :
    ricciF (gF n) (vF n) i j (cen y) = gF n i j (cen y)+2*pairF (vF n) (FF n) i j (cen y) := by
  rw [hv.einstein,stress_apply,pair_trace]; ring

theorem trace_round (z : Nagumo.Point) (hb : b z ≠ 0) :
    inverse (h z) 0 0*h z 0 0+inverse (h z) 0 1*h z 0 1+
      (inverse (h z) 1 0*h z 1 0+inverse (h z) 1 1*h z 1 1) = 2 := by
  simp only [inv_val z hb,h_val]
  simp [ident]; field_simp; ring

/-- The Einstein tensor component `G(k,ℓ) = Λ + E⊥² = −3 + 4`. -/
theorem einstein_kl (n : Bool) (y : I → ℝ) (hv : Electrovac n (cen y)) :
    einsteinOn n (cen y) kup lup = 1 := by
  obtain ⟨p1,p2,p3,p4,p5,p6⟩ := pair_cen n y
  have e : r2*r2 = 2 := r2_sq
  have hr := r2_ne
  have e2 : (1/r2)*(1/r2) = 1/2 := by field_simp; linear_combination (-1:ℂ)*e
  have hR : scalar4 n (cen y) = -12 := by
    rw [scalar4]
    simp only [sum4,ricci_cen n y hv,v_tt,v_ts,v_ta,v_st,v_ss,v_sa,v_at,v_as,v_ac,
      g_tt,g_ts,g_ta,g_st,g_ss,g_sa,g_at,g_as,g_ac,p1,p2,p3,p4,p5,p6]
    linear_combination trace_round (embed y) (center_data y)
  have hK : ricOn n (cen y) kup lup = 7 := by
    rw [ricOn]
    simp only [sum4,ricci_cen n y hv,g_tt,g_ts,g_ta,g_st,g_ss,g_sa,g_at,g_as,g_ac,
      p1,p2,p3,p4,p5,p6,kup_t,kup_s,kup_a,lup_t,lup_s,lup_a]
    linear_combination (14:ℂ)*e2
  rw [einsteinOn,hR,hK,(null_normals n y).2.2.1]; norm_num
end Treelabs.SphereForms
