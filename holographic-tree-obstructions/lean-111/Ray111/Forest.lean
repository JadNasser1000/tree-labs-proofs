module

public import Ray111.Cut
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-!
# Forests as edge sets

A finite edge set `F : Finset (Sym2 V)` is a *forest* if every edge is a bridge: after erasing
`s(a, b)`, `a` is not reachable from `b`.  `Side F a b` is the set of vertices on the `b`-side
of the edge `s(a, b)`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Ray111

open Finset

variable {V : Type*} [DecidableEq V]

/-- Reachability along edges of `F`. -/
def Conn (F : Finset (Sym2 V)) : V → V → Prop :=
  Relation.ReflTransGen fun x y => s(x, y) ∈ F

theorem Conn.mono {F F' : Finset (Sym2 V)} (h : F' ⊆ F) {x y : V} (hc : Conn F' x y) :
    Conn F x y := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail (h h2)

/-- Every edge is a bridge. -/
def Forest (F : Finset (Sym2 V)) : Prop :=
  ∀ a b, s(a, b) ∈ F → ¬ Conn (F.erase s(a, b)) b a

theorem Forest.mono {F F' : Finset (Sym2 V)} (hF : Forest F) (h : F' ⊆ F) : Forest F' :=
  fun a b hab hc => hF a b (h hab) (hc.mono (Finset.erase_subset_erase _ h))

theorem Forest.ne {F : Finset (Sym2 V)} (hF : Forest F) {a b : V} (h : s(a, b) ∈ F) : a ≠ b := by
  rintro rfl
  exact hF a a h Relation.ReflTransGen.refl

/-- The vertices on the `b`-side of the edge `s(a, b)`. -/
def Side (F : Finset (Sym2 V)) (a b : V) : Set V := {x | Conn (F.erase s(a, b)) b x}

theorem side_self (F : Finset (Sym2 V)) (a b : V) : b ∈ Side F a b := Relation.ReflTransGen.refl

theorem notMem_side {F : Finset (Sym2 V)} (hF : Forest F) {a b : V} (h : s(a, b) ∈ F) :
    a ∉ Side F a b := hF a b h

theorem side_step {F : Finset (Sym2 V)} {a b x y : V} (hx : x ∈ Side F a b) (h : s(x, y) ∈ F)
    (hne : s(x, y) ≠ s(a, b)) : y ∈ Side F a b :=
  Relation.ReflTransGen.tail hx (Finset.mem_erase.2 ⟨hne, h⟩)

theorem side_iff {F : Finset (Sym2 V)} {a b x y : V} (h : s(x, y) ∈ F) (hne : s(x, y) ≠ s(a, b)) :
    x ∈ Side F a b ↔ y ∈ Side F a b :=
  ⟨fun hx => side_step hx h hne,
   fun hy => side_step hy (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])⟩

/-- Induction principle for sides. -/
theorem side_subset {F : Finset (Sym2 V)} {y q : V} {X : Set V} (hq : q ∈ X)
    (hstep : ∀ g ∈ X, g ∈ Side F y q → ∀ h, s(g, h) ∈ F → s(g, h) ≠ s(y, q) → h ∈ X) :
    Side F y q ⊆ X := by
  intro x hx
  have : x ∈ X ∧ x ∈ Side F y q := by
    induction hx with
    | refl => exact ⟨hq, side_self F y q⟩
    | tail _ hbc ih =>
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hbc
      exact ⟨hstep _ ih.1 ih.2 _ hmem hne, side_step ih.2 hmem hne⟩
  exact this.1

theorem side_touched {F : Finset (Sym2 V)} {a b : V} (h : s(a, b) ∈ F) :
    Side F a b ⊆ {x | Touches F x} :=
  side_subset (X := {x | Touches F x}) ⟨_, h, Sym2.mem_mk_right a b⟩
    fun _ _ _ h' hgh _ => ⟨_, hgh, Sym2.mem_mk_right _ h'⟩

/-- If `q` lies on no other edge than `s(y, q)`, its side is `{q}`. -/
theorem side_leaf {F : Finset (Sym2 V)} {y q : V}
    (hq : ∀ e ∈ F, q ∈ e → e = s(y, q)) : Side F y q ⊆ {q} :=
  side_subset (X := {q}) rfl fun g hg _ h hgh hne => by
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact absurd (hq _ hgh (Sym2.mem_mk_left _ _)) hne

/-- Sides in a union of two edge sets sharing at most the vertex `t`. -/
theorem side_union {F₁ F₂ : Finset (Sym2 V)} {t y q : V}
    (hsh : ∀ v, Touches F₁ v → Touches F₂ v → v = t) (hyq : s(y, q) ∈ F₁) :
    Side (F₁ ∪ F₂) y q ⊆ Side F₁ y q ∪ {x | t ∈ Side F₁ y q ∧ Touches F₂ x} := by
  apply side_subset
  · exact Or.inl (side_self _ _ _)
  · intro g hg _ h hgh hne
    rcases Finset.mem_union.1 hgh with h1 | h2
    · rcases hg with hg | ⟨ht, hg⟩
      · exact Or.inl (side_step hg h1 hne)
      · have : g = t := hsh g ⟨_, h1, Sym2.mem_mk_left _ _⟩ hg
        subst this
        exact Or.inl (side_step ht h1 hne)
    · rcases hg with hg | ⟨ht, _⟩
      · have : g = t := hsh g (side_touched hyq hg) ⟨_, h2, Sym2.mem_mk_left _ _⟩
        subst this
        exact Or.inr ⟨hg, _, h2, Sym2.mem_mk_right _ _⟩
      · exact Or.inr ⟨ht, _, h2, Sym2.mem_mk_right _ _⟩

/-- Every side contains a vertex lying on exactly one edge (a leaf). -/
theorem exists_leaf_in_side [Fintype V] {F : Finset (Sym2 V)} (hF : Forest F) :
    ∀ (n : ℕ) (a b : V), s(a, b) ∈ F → (Side F a b).ncard ≤ n →
      ∃ q ∈ Side F a b, ∃ e ∈ F, q ∈ e ∧ ∀ e' ∈ F, q ∈ e' → e' = e := by
  intro n
  induction n with
  | zero =>
    intro a b _ hn
    have : 0 < (Side F a b).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨b, side_self F a b⟩
    omega
  | succ n ih =>
    intro a b hab hn
    by_cases hb : ∀ e' ∈ F, b ∈ e' → e' = s(a, b)
    · exact ⟨b, side_self F a b, _, hab, Sym2.mem_mk_right a b, hb⟩
    · push Not at hb
      obtain ⟨e', he', hbe', hne⟩ := hb
      obtain ⟨b', rfl⟩ : ∃ b', e' = s(b, b') := ⟨Sym2.Mem.other hbe', (Sym2.other_spec hbe').symm⟩
      have hsub : Side F b b' ⊆ Side F a b := by
        apply side_subset
        · exact side_step (side_self F a b) he' hne
        · intro g hg hg' h hgh _
          refine side_step hg hgh ?_
          intro heq
          have hga : g ∈ s(a, b) := heq ▸ Sym2.mem_mk_left g h
          rcases Sym2.mem_iff.1 hga with rfl | rfl
          · exact notMem_side hF hab hg
          · exact notMem_side hF he' hg'
      have hss : Side F b b' ⊂ Side F a b :=
        ⟨hsub, fun h => notMem_side hF he' (h (side_self F a b))⟩
      have hlt := Set.ncard_lt_ncard hss (Set.toFinite _)
      obtain ⟨q, hq, hrest⟩ := ih b b' he' (by omega)
      exact ⟨q, hsub hq, hrest⟩

/-- Splitting a forest at the vertex `t` along the edge `s(t, x)`: the branch through `x` and the
rest share at most the vertex `t`. -/
theorem exists_split_at {F : Finset (Sym2 V)} (hF : Forest F) {t x : V} (h : s(t, x) ∈ F) :
    ∃ F₁ F₂ : Finset (Sym2 V), F₁ ∪ F₂ = F ∧ Disjoint F₁ F₂ ∧ s(t, x) ∈ F₁ ∧
      (∀ v, Touches F₁ v → Touches F₂ v → v = t) ∧
      (∀ e ∈ F₁, t ∈ e → e = s(t, x)) ∧
      (∀ e ∈ F, t ∈ e → e ≠ s(t, x) → e ∈ F₂) := by
  classical
  let P : Sym2 V → Prop := fun e => e = s(t, x) ∨ ∀ v ∈ e, v ∈ Side F t x
  have ht : t ∉ Side F t x := notMem_side hF h
  have h1 : ∀ v, Touches (F.filter P) v → v = t ∨ v ∈ Side F t x := by
    rintro v ⟨e, he, hv⟩
    rcases (Finset.mem_filter.1 he).2 with rfl | hall
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (side_self F _ _)
    · exact Or.inr (hall v hv)
  have h2 : ∀ v, Touches (F.filter fun e => ¬ P e) v → v ∉ Side F t x := by
    rintro v ⟨e, he, hv⟩ hvs
    obtain ⟨heF, hP⟩ := Finset.mem_filter.1 he
    apply hP
    right
    intro u hu
    induction e using Sym2.ind with
    | _ p q =>
      have hne : s(p, q) ≠ s(t, x) := fun heq => hP (Or.inl heq)
      have hiff := side_iff (a := t) (b := x) heF hne
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact hvs
      · exact hiff.1 hvs
      · exact hiff.2 hvs
      · exact hvs
  refine ⟨F.filter P, F.filter fun e => ¬ P e, Finset.filter_union_filter_not_eq _ F,
    Finset.disjoint_filter_filter_not _ _ _, Finset.mem_filter.2 ⟨h, Or.inl rfl⟩, ?_, ?_, ?_⟩
  · intro v hv1 hv2
    rcases h1 v hv1 with rfl | hs
    · rfl
    · exact absurd hs (h2 v hv2)
  · intro e he hte
    rcases (Finset.mem_filter.1 he).2 with rfl | hall
    · rfl
    · exact absurd (hall t hte) ht
  · intro e he hte hne
    refine Finset.mem_filter.2 ⟨he, ?_⟩
    rintro (rfl | hall)
    · exact hne rfl
    · exact ht (hall t hte)

/-- The edge set of an acyclic simple graph is a forest. -/
theorem forest_of_isAcyclic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) : Forest G.edgeFinset := by
  intro a b hab hconn
  have hadj : G.Adj a b := by simpa using hab
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG hadj
  rw [SimpleGraph.isBridge_iff] at hbr
  apply hbr
  have key : ∀ x, Conn (G.edgeFinset.erase s(a, b)) b x →
      (G.deleteEdges {s(a, b)}).Reachable b x := by
    intro x hx
    induction hx with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hyz ih =>
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hyz
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨by simpa using hmem, by simpa using hne⟩
  exact (key a hconn).symm

end Ray111
