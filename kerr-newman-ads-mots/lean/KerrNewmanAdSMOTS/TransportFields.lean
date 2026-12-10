module
public import KerrNewmanAdSMOTS.SphereDiffeomorphism

/-! Transport of native scalar, metric and one-form components. Tensors
are evaluated on the derivatives of the parametrization in either native disk. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Set Filter Function Topology AxialSphere RotationAtlas Complex Real
open PoleTensors (Plane Form Tensor)
open scoped Topology ContDiff

theorem smooth_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Sphere} {p : E} (sm : ContDiffAt ℝ ∞ (fun u => (P u).val) p) (a : ℝ)
    (inside : P p∈domain a) : ContDiffAt ℝ ∞ (coords a ∘ P) p := by
  have den : ContDiffAt ℝ ∞ (fun u => 1+a*(P u).val.1) p := contDiffAt_const.add (contDiffAt_const.mul sm.fst)
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p sm.snd).div den inside.out.ne').prodMk
    ((Complex.imCLM.contDiff.contDiffAt.comp p sm.snd).div den inside.out.ne')

theorem SphereSmooth.along {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F} (sf : SphereSmooth f)
    {P : E → Sphere} {p : E} (sp : ContDiffAt ℝ ∞ (fun u => (P u).val) p) :
    ContDiffAt ℝ ∞ (f ∘ P) p := by
  have cont : ContinuousAt P p := tendsto_subtype_rng.mpr sp.continuousAt
  have disk (a : ℝ) (ha : a^2=1) (inD : P p∈domain a) := by
    have sm := (sf a ha).contDiffAt.comp p (smooth_coords sp a inD)
    exact sm.congr_of_eventuallyEq (cont.eventually ((CircleIsometry.domain_open a).mem_nhds inD)
      |>.mono (fun u hu => congrArg f (right_inv a ha _ hu).symm))
  rcases covers (P p) with n|s
  · exact disk 1 (by norm_num) n
  · exact disk (-1) (by norm_num) s

namespace RotationCoordinate
variable {A : SmoothAction} {H : Sphere → ℝ} (R : RotationCoordinate A H)

theorem transport_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Sphere → E} (sf : SphereSmooth f) (inverse : SphereSmooth (fun y => (R.equiv.symm y).val)) :
    SphereSmooth (f ∘ R.equiv.symm) := by
  intro a ha; exact contDiff_iff_contDiffAt.mpr (fun p => sf.along ((inverse a ha).contDiffAt (x:=p)))

theorem inverse_rotation (t : ℝ) (y : Sphere) : R.equiv.symm (rotate (timeRotation t) y)=A.act t (R.equiv.symm y) := by
  apply R.equiv.injective; rw [R.equiv.apply_symm_apply,R.rotation_eq,R.equiv.apply_symm_apply]

def transport_scalar (f : Sphere → ℝ) (sf : SphereSmooth f) (inv : ∀ t p, f (A.act t p)=f p)
    (smooth : SphereSmooth (fun y => (R.equiv.symm y).val)) : SphereHorizon.Scalar :=
  RotationAtlas.scalar (f ∘ R.equiv.symm) (fun u y => by
    obtain ⟨t,rfl⟩ := all_rotations u
    change f (R.equiv.symm _)=_
    rw [R.inverse_rotation,inv]; rfl) (R.transport_smooth sf smooth)

theorem scalar_value (f : Sphere → ℝ) (sf : SphereSmooth f) (inv : ∀ t p, f (A.act t p)=f p)
    (sm : SphereSmooth (fun y => (R.equiv.symm y).val)) (x : Sphere) :
    (R.transport_scalar f sf inv sm).rep (height (R.equiv x))=f x := by
  rw [SphereHorizon.Scalar.at_point]; exact congrArg f (R.equiv.symm_apply_apply x)

end RotationCoordinate

namespace NativeTensors
abbrev Fields := Tensor × Form
def pull (T : Fields) (L : Plane →L[ℝ] Plane) : Fields :=
  (((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip L).comp (T.1.comp L),T.2.comp L)

theorem pull_smooth {Q : Plane → Fields} {L : Plane → Plane →L[ℝ] Plane} {p : Plane}
    (q : ContDiffAt ℝ ∞ Q p) (l : ContDiffAt ℝ ∞ L p) : ContDiffAt ℝ ∞ (fun u => pull (Q u) (L u)) p :=
  (((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip.contDiff.contDiffAt.comp p l).clm_comp
    (q.fst.clm_comp l)).prodMk (q.snd.clm_comp l)

structure Pair where
  north : Plane → Fields
  south : Plane → Fields
  northReg : ContDiff ℝ ∞ north
  southReg : ContDiff ℝ ∞ south
  overlap : ∀ u : Plane, u≠0 → south u=pull (north (SphereAtlas.inversion u)) (fderiv ℝ SphereAtlas.inversion u)

namespace Pair
variable (D : Pair)

def inChart (d : ℝ) := if d=1 then D.north else D.south
def chartValue (d : ℝ) (P : Plane → Sphere) (p : Plane) :=
  pull (D.inChart d (coords d (P p))) (fderiv ℝ (coords d ∘ P) p)
open scoped Classical in
def atPlot (P : Plane → Sphere) (p : Plane) :=
  if P p∈domain 1 then D.chartValue 1 P p else D.chartValue (-1) P p

private theorem chart_agreement {P : Plane → Sphere} {p : Plane} (sp : ContDiffAt ℝ ∞ (fun u => (P u).val) p)
    (s : P p∈domain (-1)) (n : P p∈domain 1) : D.chartValue (-1) P p=D.chartValue 1 P p := by
  let u := coords (-1) ∘ P
  have us := smooth_coords sp (-1) s
  have nz : u p≠0 := by
    intro ze
    have eq := right_inv (-1) (by norm_num) (P p) s
    change embed (-1) _ (u p)=P p at eq
    change 0<1+1*(P p).val.1 at n
    rw [← eq,ze] at n; norm_num [embed,RotationAtlas.q] at n
  have cont : ContinuousAt P p := tendsto_subtype_rng.mpr sp.continuousAt
  have cn := cont.eventually ((CircleIsometry.domain_open (-1)).mem_nhds s)
  have nn := us.continuousAt.eventually_ne nz
  have trans : coords 1 ∘ P =ᶠ[𝓝 p] SphereAtlas.inversion ∘ u := by
    filter_upwards [cn,nn] with y hy yn
    have e := RotationAtlas.overlap (-1) (by norm_num) yn
    change coords (- -1) (embed (-1) _ (coords (-1) (P y)))=_ at e
    change coords 1 (P y)=SphereAtlas.inversion (u y)
    simpa only [neg_neg,right_inv _ _ _ hy] using e
  have is := RotationAtlas.smooth_transition.contDiffAt (isOpen_ne.mem_nhds nz)
  have chain := (is.differentiableAt (by simp)).hasFDerivAt.comp p (us.differentiableAt (by simp)).hasFDerivAt
  have fd := (chain.congr_of_eventuallyEq trans).fderiv
  change pull (D.inChart (-1) (u p)) _=pull (D.inChart 1 ((coords 1 ∘ P) p)) _
  simp only [inChart,show (-1:ℝ)≠1 by norm_num,ite_false,ite_true,trans.self_of_nhds,fd,D.overlap _ nz]
  rfl

theorem atPlot_chart {P : Plane → Sphere} {p : Plane} (sp : ContDiffAt ℝ ∞ (fun u => (P u).val) p)
    {d : ℝ} (hd : d^2=1) (inside : P p∈domain d) : D.atPlot P p=D.chartValue d P p := by
  rcases sq_eq_one_iff.mp hd with rfl|hd
  · simp [atPlot,inside]
  · subst d
    by_cases n : P p∈domain 1
    · rw [atPlot,ite_eq_left n]; exact (D.chart_agreement sp inside n).symm
    · simp [atPlot,n]

theorem along_smooth {P : Plane → Sphere} (sp : ContDiff ℝ ∞ (fun u => (P u).val)) :
    ContDiff ℝ ∞ (D.atPlot P) := by
  apply contDiff_iff_contDiffAt.mpr; intro p
  have cont : Continuous P := continuous_induced_rng.mpr sp.continuous
  have chart (d : ℝ) (hd : d^2=1) (inside : P p∈domain d) : ContDiffAt ℝ ∞ (D.atPlot P) p := by
    have v := smooth_coords sp.contDiffAt d inside
    have smooth : ContDiff ℝ ∞ (D.inChart d) := by unfold inChart; split <;> first | exact D.northReg | exact D.southReg
    have c := pull_smooth (smooth.contDiffAt.comp p v) (v.fderiv_right (m:=∞) (by simp))
    apply c.congr_of_eventuallyEq
    exact ((cont.tendsto p).eventually ((CircleIsometry.domain_open d).mem_nhds inside)).mono
      (fun y hy => D.atPlot_chart sp.contDiffAt hd hy)
  rcases covers (P p) with n|s
  · exact chart 1 (by norm_num) n
  · exact chart (-1) (by norm_num) s

theorem along_comp {P : Plane → Sphere} {g : Plane → Plane} {p : Plane}
    (sp : ContDiffAt ℝ ∞ (fun u => (P u).val) (g p)) (sg : ContDiffAt ℝ ∞ g p) :
    D.atPlot (P ∘ g) p=pull (D.atPlot P (g p)) (fderiv ℝ g p) := by
  have chart (d : ℝ) (hd : d^2=1) (inside : P (g p)∈domain d) : D.atPlot (P ∘ g) p=pull (D.atPlot P (g p)) (fderiv ℝ g p) := by
    rw [D.atPlot_chart (P:=P ∘ g) (sp.comp p sg) hd inside,D.atPlot_chart sp hd inside]
    have der := ((smooth_coords sp d inside).differentiableAt (by simp)).hasFDerivAt.comp p
      (sg.differentiableAt (by simp)).hasFDerivAt
    change pull _ (fderiv ℝ ((coords d ∘ P) ∘ g) p)=_
    rw [der.fderiv]; rfl
  rcases covers (P (g p)) with n|s
  · exact chart 1 (by norm_num) n
  · exact chart (-1) (by norm_num) s

end Pair
end NativeTensors
end KerrNewmanAdSMOTS.SphereOrbits
