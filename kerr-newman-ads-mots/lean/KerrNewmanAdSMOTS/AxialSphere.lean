module
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
/-! Orbit coordinates and descent of invariant fields for the standard axial
action on the two-sphere in ℝ × ℂ. The direction of the axis is fixed here. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.AxialSphere
open Set
abbrev Sphere := {p : ℝ × ℂ // p.1^2 + ‖p.2‖^2 = 1}
abbrev Heights := Icc (-1:ℝ) 1

def rotate (u : Circle) (p : Sphere) : Sphere :=
  ⟨(p.val.1,(u:ℂ)*p.val.2), by simpa [norm_mul] using p.property⟩

theorem action_laws (p : Sphere) (u v : Circle) :
    rotate 1 p = p ∧ rotate (u*v) p = rotate u (rotate v p) := by
  constructor <;> apply Subtype.ext <;> simp [rotate,mul_assoc]

def height (p : Sphere) : Heights :=
  ⟨p.val.1,by
    have e := p.property
    constructor <;> nlinarith [sq_nonneg ‖p.val.2‖,sq_nonneg (p.val.1+1),sq_nonneg (p.val.1-1)]⟩

def sectionPoint (x : Heights) : Sphere :=
  ⟨(x.val,(Real.sqrt (1-x.val^2) : ℝ)), by
    have pos := mul_nonneg (sub_nonneg.mpr x.property.2) (show 0 ≤ 1+x.val by linarith [x.property.1])
    have hs : 0 ≤ 1-x.val^2 := by nlinarith
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hs]⟩

theorem height_section (x : Heights) : height (sectionPoint x) = x := rfl

theorem continuous_height : Continuous height := (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem continuous_section : Continuous sectionPoint := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.prodMk (Complex.continuous_ofReal.comp
    ((continuous_const.sub (continuous_subtype_val.pow 2)).sqrt))

/-- Latitude circles are precisely the orbits, including both singleton poles. -/
theorem orbit_iff (p q : Sphere) : (∃ u, rotate u p = q) ↔ height p = height q := by
  constructor
  · rintro ⟨u,rfl⟩; rfl
  · intro hh
    have hz : p.val.1 = q.val.1 := congrArg Subtype.val hh
    have ne : ‖p.val.2‖ = ‖q.val.2‖ := by
      have hp := p.property
      have hq := q.property
      rw [hz] at hp
      nlinarith [norm_nonneg p.val.2,norm_nonneg q.val.2]
    by_cases hn : p.val.2 = 0
    · have hq : q.val.2 = 0 := norm_eq_zero.mp (by simpa [hn] using ne.symm)
      exact ⟨1,Subtype.ext (Prod.ext hz (by simp [rotate,hn,hq]))⟩
    · let u : Circle := ⟨q.val.2/p.val.2, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div,← ne,div_self (norm_ne_zero_iff.mpr hn)])⟩
      refine ⟨u,Subtype.ext (Prod.ext hz ?_)⟩
      change (q.val.2/p.val.2)*p.val.2=q.val.2
      field_simp

theorem free_away_from_poles (p : Sphere) (h : p.val.2 ≠ 0) (u : Circle) :
    rotate u p = p ↔ u=1 := by
  constructor
  · intro e
    have eq := congrArg (fun t : Sphere => t.val.2) e
    change (u:ℂ)*p.val.2 = p.val.2 at eq
    exact Circle.ext (mul_right_cancel₀ h (eq.trans (one_mul _).symm))
  · rintro rfl; exact (action_laws p 1 1).1

/-- Continuous invariant fields factor uniquely through the complete
closed orbit interval. Continuity at the two fixed points is included. -/
theorem invariant_descent {V : Type*} [TopologicalSpace V] (f : Sphere → V)
    (hc : Continuous f) (inv : ∀ u p, f (rotate u p) = f p) :
    ∃! g : Heights → V, Continuous g ∧ ∀ p, g (height p) = f p := by
  refine ⟨f ∘ sectionPoint,⟨hc.comp continuous_section,?_⟩,?_⟩
  · intro p
    obtain ⟨u,hu⟩ := (orbit_iff p (sectionPoint (height p))).mpr rfl
    exact (congrArg f hu).symm.trans (inv u p)
  · intro g hg; funext x; exact hg.2 (sectionPoint x)

end KerrNewmanAdSMOTS.AxialSphere
