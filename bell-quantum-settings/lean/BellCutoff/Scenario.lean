module
public import BellCutoff.Coordinates
@[expose] public section
namespace BellCutoff.Coordinates
open Set
variable {I A Y : Type*} [Fintype I] [Fintype A] [Fintype Y]
  [DecidableEq I] [DecidableEq A] [DecidableEq Y]

abbrev Replies (I A Y : Type*) := (I → Option A) × (Y → Bool)
noncomputable def Local : Set (Space I A Y) :=
  convexHull ℝ (range fun r : Replies I A Y => vertex r.1 r.2)

abbrev Retain (d : Y) := {y : Y // y ≠ d}
def drop (d : Y) : Space I A Y →ₗ[ℝ] Space I A (Retain d) where
  toFun p k := p (k.1.map Subtype.val, k.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [Fintype A] [Fintype Y] [DecidableEq I] [DecidableEq Y] in
theorem drop_vertex (d : Y) (s : I → Option A) (b : Y → Bool) :
    drop d (vertex s b) = vertex s (fun k : Retain d => b k.val) := by
  funext k
  rcases k with ⟨_ | y,x⟩ <;> rfl

/-- A span certificate in concrete marginal coordinates. It suffices to show
that a test vanishing on the restrictions of all saturating replies vanishes
on every deterministic reply. The latter vectors span the full coordinate
space, including the homogeneous normalization coordinate. -/
theorem restricted_span {V : Type*} (d : Y) (sat : V → Replies I A Y)
    (cert : ∀ F : Space I A (Retain d) →ₗ[ℝ] ℝ,
      (∀ v, F (drop d (vertex (sat v).1 (sat v).2)) = 0) →
      ∀ (s : I → Option A) (b : Retain d → Bool), F (vertex s b) = 0)
    (x : Space I A (Retain d)) : x ∈ Submodule.span ℝ
      (range fun v => drop d (vertex (sat v).1 (sat v).2)) := by
  apply in_span_of_tests
  intro F h
  have kernel : Submodule.span ℝ
      (range fun z : Replies I A (Retain d) => vertex z.1 z.2) ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    exact cert F h z.1 z.2
  exact kernel (deterministic_span x)

/-- An actual nonlocality endpoint from a deletion rank certificate. Q can
be the finite-flag convex hull of explicitly given quantum strategies.
The separator is nonnegative on the full deterministic polytope. -/
theorem cutoff_of_rank {V : Type*} [Fintype V] [Nonempty V] (sat : V → Replies I A Y)
    (Q : Set (Space I A Y)) (conv : Convex ℝ Q)
    (quant : ∀ v, vertex (sat v).1 (sat v).2 ∈ Q)
    (q : Space I A Y) (hq : q ∈ Q) (norm : q (none,none) = 1)
    (F : Space I A Y →ₗ[ℝ] ℝ) (bound : ∀ s b, 0 ≤ F (vertex s b))
    (tight : ∀ v, F (vertex (sat v).1 (sat v).2) = 0) (viol : F q < 0)
    (cert : ∀ d : Y, ∀ G : Space I A (Retain d) →ₗ[ℝ] ℝ,
      (∀ v, G (drop d (vertex (sat v).1 (sat v).2)) = 0) →
      ∀ s b, G (vertex s b) = 0) :
    ∃ p ∈ Q, p ∉ Local ∧ ∀ d : Y, drop d p ∈ Local := by
  have loc (d : Y) (v : V) : drop d (vertex (sat v).1 (sat v).2) ∈ Local := by
    rw [drop_vertex]
    exact subset_convexHull ℝ _ ⟨((sat v).1, fun y => (sat v).2 y.val),rfl⟩
  let normMap (d : Y) : Space I A (Retain d) →ₗ[ℝ] ℝ := LinearMap.proj (none,none)
  have normMapEq (d : Y) (p : Space I A (Retain d)) : normMap d p = p (none,none) := rfl
  obtain ⟨p,hp,hf,hd⟩ := local_after_deletions Q conv
    (fun d : Y => (Local : Set (Space I A (Retain d))))
    (fun _ => convex_convexHull ..) drop (fun v => vertex (sat v).1 (sat v).2)
    q hq quant loc normMap (fun d => by rw [normMapEq]; exact norm)
    (fun d v => by rw [normMapEq]; change (1:ℝ)*1=1; ring)
    (fun d => restricted_span d sat (cert d) _) F tight viol
  refine ⟨p,hp,?_,hd⟩
  have half : Convex ℝ {z : Space I A Y | 0 ≤ F z} := by
    intro x hx y hy a b ha hb _
    change 0 ≤ F (a • x + b • y)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have incl : (Local : Set (Space I A Y)) ⊆ {z | 0 ≤ F z} := by
    apply convexHull_min _ half
    rintro _ ⟨⟨s,b⟩,rfl⟩
    exact bound s b
  exact fun h => (not_lt_of_ge (incl h)) hf

end BellCutoff.Coordinates
