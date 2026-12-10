module
public import KerrNewmanAdSMOTS.AxialSphere
public import KerrNewmanAdSMOTS.IntervalExtension
public import KerrNewmanAdSMOTS.PoleTensors
public import Mathlib.Topology.Order.ProjIcc
/-! Smooth invariant scalar fields on the standard rotation sphere, over
the entire closed height interval, using the two stereographic meridians. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereFields
open Set Real Filter AxialSphere RadialSmooth
open scoped ContDiff Topology
abbrev bounds := Icc (-1:ℝ) 1

def meridian (a : ℝ) (ha : a^2=1) (r : ℝ) : Sphere :=
  ⟨(a*((1-r^2)/(1+r^2)),((2*r/(1+r^2) : ℝ) : ℂ)), by
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,ha,one_mul]
    field_simp; ring⟩

def value (f : Sphere → ℝ) (z : ℝ) :=
  f (sectionPoint (projIcc (-1:ℝ) 1 (by norm_num) z))

theorem descends (f : Sphere → ℝ) (inv : ∀ u p, f (rotate u p)=f p)
    (p : Sphere) : value f (height p) = f p := by
  obtain ⟨u,hu⟩ := (orbit_iff p (sectionPoint (height p))).mpr rfl
  unfold value; rw [projIcc_of_mem _ (height p).property]
  exact (congrArg f hu).symm.trans (inv u p)

private theorem even_on_meridian (f : Sphere → ℝ) (inv : ∀ u p, f (rotate u p)=f p)
    (a : ℝ) (ha : a^2=1) (r : ℝ) : f (meridian a ha (-r)) = f (meridian a ha r) := by
  rw [← descends f inv (meridian a ha (-r)),← descends f inv (meridian a ha r)]
  change value f (a*((1-(-r)^2)/(1+(-r)^2)))=_
  simp [meridian,height]

private def ratio (a z : ℝ) := (1-a*z)/(1+a*z)

private theorem polar_value (f : Sphere → ℝ) (inv : ∀ u p, f (rotate u p)=f p)
    (a : ℝ) (ha : a^2=1) {z : ℝ} (hp : 0 < 1+a*z) (hm : 0 ≤ 1-a*z) :
    value f z = inSquare (f ∘ meridian a ha) (ratio a z) := by
  have nn : 0 ≤ ratio a z := div_nonneg hm hp.le
  have h : (height (meridian a ha (sqrt (ratio a z))) : ℝ)=z := by
    change a*((1-(sqrt (ratio a z))^2)/(1+(sqrt (ratio a z))^2))=z
    rw [Real.sq_sqrt nn]
    have nonzero : 1+ratio a z ≠ 0 := by linarith
    field_simp [nonzero]
    unfold ratio
    field_simp [hp.ne']
    linear_combination 2*z*ha
  exact (congrArg (value f) h).symm.trans (descends f inv _)

/-- Smoothness along each signed stereographic meridian is all that is used.
In particular the theorem applies to pullbacks of smooth scalar fields in
the two ordinary stereographic charts. -/
theorem smooth_height (f : Sphere → ℝ) (inv : ∀ u p, f (rotate u p)=f p)
    (smooth : ∀ (a : ℝ) (ha : a^2=1), ContDiff ℝ ∞ (f ∘ meridian a ha)) :
    ContDiffOn ℝ ∞ (value f) bounds := by
  intro x hx
  obtain ⟨a,ha,openAt,upper⟩ : ∃ a : ℝ, ∃ _ : a^2=1,
      0 < 1+a*x ∧ ∀ z ∈ bounds, 0 ≤ 1-a*z := by
    by_cases hz : 0 ≤ x
    · exact ⟨1,by norm_num,by linarith,fun z hz => by linarith [hz.2]⟩
    · exact ⟨-1,by norm_num,by linarith,fun z hz => by linarith [hz.1]⟩
  let U := {z : ℝ | 0 < 1+a*z}
  have hop : IsOpen U := isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hu : U ∈ 𝓝 x := hop.mem_nhds openAt
  let S := bounds ∩ U
  have hs : S ∈ 𝓝[bounds] x := inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hu)
  apply ContDiffWithinAt.mono_of_mem_nhdsWithin (s:=S) _ hs
  have sm := (even_in_square (smooth a ha) (even_on_meridian f inv a ha)).1
  have hratio : ContDiffOn ℝ ∞ (ratio a) S := (contDiffOn_const.sub (contDiffOn_const.mul
    contDiffOn_id)).div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
      (fun _ hz => ne_of_gt hz.2)
  have map : MapsTo (ratio a) S (Ici 0) := fun z hz => div_nonneg (upper z hz.1) hz.2.le
  exact ((sm.comp hratio map).congr (fun z hz => polar_value f inv a ha hz.2 (upper z hz.1))) x ⟨hx,openAt⟩

/-- A globally differentiable representative which agrees with the actual scalar
on every orbit, including the poles. -/
theorem representative (f : Sphere → ℝ) (inv : ∀ u p, f (rotate u p)=f p)
    (smooth : ∀ (a : ℝ) (ha : a^2=1), ContDiff ℝ ∞ (f ∘ meridian a ha)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ∀ p : Sphere, g (height p)=f p := by
  obtain ⟨g,dg,hg⟩ := IntervalExtension.extend (by norm_num : (-1:ℝ)<1) 2 (value f)
    ((smooth_height f inv smooth).of_le (by simp))
  exact ⟨g,dg,fun p => (hg (height p).property).trans (descends f inv p)⟩

end KerrNewmanAdSMOTS.SphereFields
