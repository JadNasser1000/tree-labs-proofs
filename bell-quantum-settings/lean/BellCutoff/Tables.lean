module
public import BellCutoff.Realize
@[expose] public section
namespace BellCutoff.Realize
open Coordinates Outcomes Set
noncomputable section
variable {I A Y D : Type*} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]

omit [Fintype D] in
theorem full_local_image (e : D ≃ Option A) :
    full e '' (Coordinates.Local : Set (Space I A Y)) = Outcomes.Local := by
  rw [Coordinates.Local,(full e).image_convexHull,Outcomes.Local]
  congr 1
  ext t; constructor
  · rintro ⟨_,⟨⟨s,b⟩,rfl⟩,rfl⟩
    exact ⟨(fun i => e.symm (s i),b),(full_vertex e s b).symm⟩
  · rintro ⟨⟨s,b⟩,rfl⟩
    refine ⟨vertex (fun i => e (s i)) b,⟨(_,b),rfl⟩,?_⟩
    simp [full_vertex]

omit [Fintype D] [DecidableEq D] [DecidableEq A] in
theorem full_injective (i₀ : I) (y₀ : Y) (e : D ≃ Option A) :
    Function.Injective (full (I:=I) (Y:=Y) e) := by
  intro p q h
  have ent (y : Option Y) (i : I) (a : Option A) : entry y i a p = entry y i a q := by
    have right (j : Y) := congrFun (congrFun (congrFun (congrFun h i) j) (e.symm a)) true
    have left := congrFun (congrFun (congrFun (congrFun h i) y₀) (e.symm a)) false
    simp only [full,LinearMap.coe_mk,AddHom.coe_mk,Bool.false_eq_true,ite_true,ite_false,Equiv.apply_symm_apply] at right left
    cases y with
    | none => linarith only [left,right y₀]
    | some j => exact right j
  funext k; rcases k with ⟨y,x⟩
  cases x with
  | some t => exact ent _ t.1 (some t.2)
  | none =>
    have hn := ent y i₀ none
    simp only [entry,LinearMap.sub_apply,LinearMap.sum_apply,at_eval] at hn
    have es (a : A) : p (y,some (i₀,a)) = q (y,some (i₀,a)) := ent _ _ (some a)
    simp_rw [es] at hn; linarith

omit [Fintype D] [DecidableEq D] [DecidableEq A] in
theorem full_drop (e : D ≃ Option A) (d : Y) (p : Space I A Y) :
    full e (drop d p) = Outcomes.restrict (d:=d) (full e p) := by
  funext i y a b; cases b <;> cases h : e a <;>
    simp [full,entry,h,drop,Outcomes.restrict,at_eval,LinearMap.sum_apply]

/-- Translate the homogeneous marginal-coordinate certificate into an actual
conditional probability table, then enlarge Bob's output alphabet. -/
theorem physical_cutoff {E : Type*} [Fintype E] [DecidableEq E] (e : D ≃ Option A)
    (i₀ : I) (y₀ : Y) (p : Space I A Y) (hq : p ∈ flags e)
    (hn : p ∉ Coordinates.Local) (hd : ∀ d : Y, drop d p ∈ Coordinates.Local) :
    ∃ t : Table I Y D (Bool ⊕ E), t ∈ Outcomes.Quantum ∧ t ∉ Outcomes.Local ∧
      ∀ d : Y, Outcomes.restrict (d:=d) t ∈ Outcomes.Local := by
  refine ⟨Outcomes.pad (full e p),cutoff_padding false _ (full_quantum e hq) ?_ ?_⟩
  · rw [← full_local_image e]
    rintro ⟨q,hq',he⟩; exact hn (full_injective i₀ y₀ e he ▸ hq')
  · intro d; rw [← full_drop,← full_local_image e]; exact ⟨_,hd d,rfl⟩

end
end BellCutoff.Realize
