module
public import KerrNewmanAdSMOTS.PhysicalExpansion
public import KerrNewmanAdSMOTS.PhysicalDiskBound

/-! Geometric past-null stability tested on smooth deformations of an ordinary
embedded disk. The expansion is the metric trace of the covariant derivative
of the outgoing null normal on the deformed surfaces. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.EmbeddedTube
open Set Filter Function TubeNormal TubeMetric TubeDifferential
open PoleTensors (Plane)
open scoped Topology ContDiff

/-- The parametrized base leaf is marginal and its expansion has nonnegative
first variation along the physical past-null speed. Parameters 2 and 3 run
on the cut and parameter 1 runs along the deformation. -/
def PastNullStable (g : V → Form) (X k l : Plane → V) (speed : Plane → ℝ) (p₀ : Plane) : Prop :=
  ∀ (φ : V → Plane) (Y K : V → V), φ 0=p₀ → ContDiffAt ℝ 3 φ 0 → ContDiffAt ℝ 3 Y 0 →
    ContDiffAt ℝ 2 K 0 → det (g (Y 0)) (vec Y 2 0) (vec Y 3 0)≠0 →
    (∀ᶠ p in 𝓝 (0:V), let q := proj 2 p
      Y q=X (φ q) ∧ K q=k (φ q) ∧ vec Y 1 q=(-speed (φ q)) • l (φ q)) →
    (∀ᶠ p in 𝓝 (0:V), let G := g (Y p)
      G (K p) (K p)=0 ∧ G (vec Y 2 p) (K p)=0 ∧ G (vec Y 3 p) (K p)=0) →
    let θ (t : ℝ) := cutTrace g Y K (ray 1 t)
    θ 0=0 ∧ 0≤deriv θ 0

def stretch (c : ℝ) : V →L[ℝ] V := ContinuousLinearMap.pi fun i =>
  (if i.val=1 then c else 1) • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

private theorem stretch_axis (c : ℝ) (i : Nat) : stretch c (axis i)=(if i=1 then c else 1) • axis i := by
  funext j
  change (if j.val=1 then c else 1)*(if j.val=i then 1 else 0)=(if i=1 then c else 1)*(if j.val=i then 1 else 0)
  by_cases e : j.val=i
  · simp [e]
  · simp [e]

private theorem stretch_leaf (c : ℝ) (p : V) : stretch c (proj 2 p)=proj 2 p := by
  funext i
  change (if i.val=1 then c else 1)*((if i.val<2 then (0:V →L[ℝ] ℝ) else ContinuousLinearMap.proj i) p)=((if i.val<2 then (0:V →L[ℝ] ℝ) else ContinuousLinearMap.proj i) p)
  by_cases e : i.val=1
  · simp [e]
  · simp [e]

private theorem stretch_vec {f : V → V} {c : ℝ} {p : V} (df : DifferentiableAt ℝ f (stretch c p)) (i : Nat) :
    vec (f ∘ stretch c) i p=(if i=1 then c else 1) • vec f i (stretch c p) := by
  unfold vec; rw [fderiv_comp _ df (stretch c).differentiableAt,(stretch c).fderiv,ContinuousLinearMap.comp_apply,stretch_axis,map_smul]

private theorem trace_scale (g : V → Form) {Y K : V → V} (sy : ContDiffAt ℝ 3 Y 0) (sk : ContDiffAt ℝ 2 K 0) (c : ℝ) :
    (fun t => cutTrace g (Y ∘ stretch c) (K ∘ stretch c) (ray 1 t)) =ᶠ[𝓝 0]
      fun t => cutTrace g Y K (ray 1 (c*t)) := by
  have ts : Tendsto (fun t => stretch c (ray 1 t)) (𝓝 0) (𝓝 0) := by
    let L := (stretch c).comp (ContinuousLinearMap.toSpanSingleton ℝ (axis 1))
    change Tendsto L _ _; simpa only [map_zero] using L.continuous.tendsto 0
  filter_upwards [ts.eventually (sy.eventually (by decide)),ts.eventually (sk.eventually (by decide))] with t dy dk
  have er : stretch c (ray 1 t)=ray 1 (c*t) := by simp [ray,stretch_axis,smul_smul,mul_comm]
  simp only [cutTrace,stretch_vec (dy.differentiableAt (by decide)),stretch_vec (dk.differentiableAt (by decide)),
    show (2:Nat)≠1 by decide,show (3:Nat)≠1 by decide,ite_false,one_smul,comp_apply,er]

end KerrNewmanAdSMOTS.EmbeddedTube

namespace KerrNewmanAdSMOTS.LatitudePatch
open Real Set Filter Function TubeDifferential TubeNormal TubeMetric TubeBound EmbeddedTube SphereHorizon AxialSphere SphereAtlas RotationAtlas
open PoleTensors (Plane)
open scoped Topology ContDiff
variable {D : Data} {x : ℝ}

theorem height_patch {p : V} (inside : (affine D x p).1∈Ioo (-1:ℝ) 1) :
    (height (embed 1 (by norm_num) (patch D x p))).val=D.polar.heightOfArea (affine D x p).1 := by
  let u := affine D x p
  let z := D.polar.heightOfArea u.1
  let θ := u.2-(gauge D z-gauge D (D.polar.heightOfArea x))
  have hz := D.polar.inverse_maps.2 inside
  have sq : RotationAtlas.q (position (z,θ))=(rAt z)^2 := by
    unfold RotationAtlas.q position; dsimp only
    linear_combination (rAt z)^2*Real.cos_sq_add_sin_sq θ
  change 1*((1-RotationAtlas.q (position (z,θ)))/(1+RotationAtlas.q (position (z,θ))))=z
  change z∈Ioo (-1:ℝ) 1 at hz
  have rs : (rAt z)^2=(1-z)/(1+z) := (radius hz).2.1
  rw [sq,one_mul]; apply (div_eq_iff (show 1+(rAt z)^2≠0 by positivity)).mpr
  rw [rs]; field_simp [show 1+z≠0 by linarith [hz.1]]; ring

namespace EmbeddedDisk
variable (B : EmbeddedDisk D x) (hx : x∈Ioo (-1:ℝ) 1) (v : Scalar) (pos : ∀ p, 0<v.fn p)

theorem stability (phys : PastNullStable B.ambient B.X B.k B.l (v.fn ∘ embed 1 (by norm_num)) (patch D x 0)) :
    let S := B.tube hx v pos; S.expansion 0=0 ∧ 0≤deriv S.expansion 0 := by
  let S := B.tube hx v pos
  let N := patch D x
  let speed := Surface.speed D v
  let c := speed x
  have hcenter : (affine D x 0).1=x := by simp [affine,coord]
  have speedAt {p : V} (inside : (affine D x p).1∈Ioo (-1:ℝ) 1) :
      speed (affine D x p).1=v.fn (embed 1 (by norm_num) (N p)) :=
    (congrArg v.rep (height_patch inside)).symm.trans (v.at_point _)
  have cp : 0<c := by
    have eq := speedAt (p:=0) (by rw [hcenter]; exact hx)
    rw [hcenter] at eq; change 0<speed x; rw [eq]; exact pos _
  have regY := S.cuts_reg
  have regK := S.normal_info.1
  have sm (n : ℕ) {f : V → V} (r : ContDiffAt ℝ n f 0) : ContDiffAt ℝ n (f ∘ stretch c) 0 :=
    (show ContDiffAt ℝ n f (stretch c 0) by rwa [map_zero]).comp 0 (stretch c).contDiff.contDiffAt
  have sy := (sm 4 regY).of_le (by decide : (3:ℕ∞ω)≤4)
  have sk := (sm 3 regK).of_le (by decide : (2:ℕ∞ω)≤3)
  have ps : Tendsto (proj 2) (𝓝 (0:V)) (𝓝 0) := by simpa only [map_zero] using (proj 2).continuous.tendsto 0
  have ts : Tendsto (stretch c) (𝓝 (0:V)) (𝓝 0) := by simpa only [map_zero] using (stretch c).continuous.tendsto 0
  have dbase (i : Nat) : ∀ᶠ p in 𝓝 (0:V), let q := proj 2 p
      vec (S.cuts ∘ stretch c) i q=(if i=1 then c else 1) • vec S.cuts i q := by
    filter_upwards [ps.eventually (regY.eventually (by decide))] with p r
    have dr : DifferentiableAt ℝ S.cuts (stretch c (proj 2 p)) := by rw [stretch_leaf]; exact r.differentiableAt (by decide)
    dsimp only; rw [stretch_vec dr,stretch_leaf]
  have fr := S.frame.self_of_nhds
  have vec0 (i : Nat) (hi : 2 ≤ i) : vec (S.cuts ∘ stretch c) i 0=vec S.X i 0 := by
    have val := (dbase i).self_of_nhds
    have eq := (S.central_vec i (by omega)).self_of_nhds
    simpa only [map_zero,show i≠1 by omega,show 1≠i by omega,ite_false,one_smul] using val.trans (congrArg ((if i=1 then c else 1) • ·) eq)
  have yy : (S.cuts ∘ stretch c) 0=S.X 0 := by simpa [comp_apply] using S.cuts_leaf 0
  have good : ∀ᶠ p in 𝓝 (0:V), (affine D x (proj 2 p)).1∈Ioo (-1:ℝ) 1 := by
    have con := (affine_derivative D x (0:V)).continuousAt.fst
    exact ps.eventually (con.eventually (isOpen_Ioo.mem_nhds (show (affine D x 0).1∈Ioo (-1:ℝ) 1 by rw [hcenter]; exact hx)))
  have test := phys N (S.cuts ∘ stretch c) (S.normal ∘ stretch c) rfl
    ((patch_smooth D hx).of_le (by simp)) sy sk (by
      rw [yy,vec0 2 (by decide),vec0 3 (by decide)]; change det (S.ambient (S.X 0)) _ _≠0; simpa only [map_zero] using fr.nondegenerate)
    (by
      filter_upwards [S.normal_leaf,S.central_vec 1 (by decide),dbase 1,good] with p nk vk ck inside
      let q := proj 2 p
      simp only [comp_apply,stretch_leaf,S.cuts_leaf,nk]
      refine ⟨rfl,rfl,?_⟩
      change vec (S.cuts ∘ stretch c) 1 q=_
      rw [ck,vk]; simp only [ite_true]
      change c • ((-profileAt D speed x (q 2)) • B.l (N q))= (-v.fn (embed 1 _ (N q))) • B.l (N q)
      rw [smul_smul,← speedAt inside]; congr 1
      change c * -(speed (affine D x q).1/c)=_
      field_simp [cp.ne']; rfl)
    (by
      filter_upwards [ts.eventually S.normal_info.2.2,ts.eventually (regY.eventually (by decide))] with p norm reg
      have e (i : Nat) (hi : i≠1) := (stretch_vec (reg.differentiableAt (by decide)) i).trans
        (by simp only [hi,ite_false,one_smul] : _=vec S.cuts i (stretch c p))
      change _ ∧ _ ∧ _
      rw [e 2 (by decide),e 3 (by decide)]; exact norm)
  let f (t : ℝ) := cutTrace B.ambient S.cuts S.normal (ray 1 t)
  have same := trace_scale B.ambient (S.cuts_reg.of_le (by decide : (3:ℕ∞ω)≤4)) (S.normal_info.1.of_le (by decide : (2:ℕ∞ω)≤3)) c
  have v0 := same.self_of_nhds
  change _=f (c*0) at v0
  rw [mul_zero] at v0
  refine ⟨S.physical_trace.self_of_nhds.trans (v0.symm.trans test.1),?_⟩
  rw [S.physical_trace.deriv_eq]
  have d := test.2
  rw [same.deriv_eq] at d
  change 0≤deriv (fun t => f (c*t)) 0 at d
  rw [deriv_comp_mul_left,mul_zero,smul_eq_mul] at d
  exact nonneg_of_mul_nonneg_right d cp

end EmbeddedDisk
end KerrNewmanAdSMOTS.LatitudePatch
