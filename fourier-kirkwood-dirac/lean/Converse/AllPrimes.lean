module
public import Converse.GridCover
public import Converse.OddLines
public import Converse.KleinSection
public import Converse.Reindex
@[expose] public section

noncomputable section
open scoped Classical
open Spriet.Eq12 Spriet.Compact12
namespace Spriet.Converse.Grid
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem coord_sign (t : EdgeTables (ZMod p) (ZMod q)) (H : Subgroup (Grid p q))
    (h : ∃ u v : Prop, ∀ a b, point a b ∈ H ↔ (u ∨ a=0) ∧ (v ∨ b=0))
    (hn : ∀ a b, 0 ≤ t.ab a b ∧ 0 ≤ t.cb a b ∧ 0 ≤ t.cd a b ∧ 0 ≤ t.ad a b)
    (x : Grid p q) (γ : Grid p q →* Circle) : 0 ≤ score t.weight (packetProjector H x γ) := by
  obtain ⟨u,v,shape⟩ := h
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d,rfl⟩ := all_characters γ
  change 0 ≤ score t.weight (packetProjector H (point a b) (chi c d))
  rw [axis_score t H u v shape]
  by_cases hu : u <;> by_cases hv : v <;> simp only [hu,hv,ite_true,ite_false]
  · exact (hn c d).2.2.1
  · exact (hn c b).2.1
  · exact (hn a d).2.2.2
  · exact (hn a b).1

/-- One analytic construction for every pair of distinct primes, including 2 and 3. -/
theorem distinct_prime_separator (hpq : p ≠ q) : HasFiniteSeparator (Grid p q) := by
  let t := EdgeTables.binary (0 : ZMod p) 1 (0 : ZMod q) 1
  apply separator_from_grid t
  · intro H x γ
    obtain ⟨u,v,shape⟩ := distinct_prime_subgroups hpq (Subgroup.toAddSubgroup' H)
    exact coord_sign t H ⟨u,v,shape⟩ (fun a b => ⟨EdgeTables.pair_nonneg ..,
      EdgeTables.pair_nonneg ..,EdgeTables.pair_nonneg ..,EdgeTables.pair_nonneg ..⟩) x γ
  · intro a b c d
    by_contra! h
    have pos {i k : ZMod p} {j l : ZMod q} {a : ZMod p} {b : ZMod q}
        (e : EdgeTables.pair i k j l a b ≠ 0) :=
      (EdgeTables.pair_pos i k j l a b).mp (lt_of_le_of_ne (EdgeTables.pair_nonneg ..) e.symm)
    exact binary_edge_cover (zero_ne_one : (0 : ZMod p) ≠ 1) (zero_ne_one : (0 : ZMod q) ≠ 1)
      a c b d ⟨pos h.1,pos h.2.1,pos h.2.2.1,pos h.2.2.2⟩
  · apply (EdgeTables.pair_pos ..).mpr
    exact Or.inl ⟨rfl,rfl⟩
  · simp [t,EdgeTables.binary,EdgeTables.pair,EdgeTables.atom]
  · intro b hb
    simp [t,EdgeTables.binary,EdgeTables.pair,EdgeTables.atom,hb]

/-- The translated diagonal on the fourth edge also handles all odd equal primes. -/
theorem odd_prime_separator (hodd : (2 : ZMod p) ≠ 0) : HasFiniteSeparator (Grid p p) := by
  let t := EdgeTables.diagonal (p := p)
  apply separator_from_grid t
  · intro H x γ
    rcases equal_prime_subgroups (Subgroup.toAddSubgroup' H) with h|⟨s,hs,shape⟩
    · have hpos (a b : ZMod p) : 0 ≤ EdgeTables.atom a b := by unfold EdgeTables.atom; split <;> positivity
      exact coord_sign t H h (fun a b => ⟨hpos a b,hpos a b,hpos a b,hpos (a+1) b⟩) x γ
    · obtain ⟨a,b⟩ := x
      obtain ⟨c,d,rfl⟩ := all_characters γ
      change 0 ≤ score t.weight (packetProjector H (point a b) (chi c d))
      rw [line_score t.weight H s shape]
      exact odd_line_score_nonneg hodd s _ _ hs
  · intro a b c d
    by_contra! h
    have eq {x y : ZMod p} (ne : EdgeTables.atom x y ≠ 0) : y=x := by
      by_contra h; simp [EdgeTables.atom,h] at ne
    exact odd_edge_cover a b c d ⟨(eq h.1).symm,(eq h.2.1).symm,(eq h.2.2.1).symm,eq h.2.2.2⟩
  · simpa [t,EdgeTables.diagonal,EdgeTables.atom] using (Fact.out : p.Prime).pos
  · simp [t,EdgeTables.diagonal,EdgeTables.atom]
  · intro b h
    simp [t,EdgeTables.diagonal,EdgeTables.atom,h]

theorem all_prime_separators (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : HasFiniteSeparator (Grid p q) := by
  by_cases h : p=q
  · subst q
    by_cases h₂ : p=2
    · subst p
      let e := ((ZMod.finEquiv 2).toAddEquiv.prodCongr (ZMod.finEquiv 2).toAddEquiv).symm.toMultiplicative
      exact Klein.klein_block_certificate e
    · apply odd_prime_separator
      change ((2 : ℕ) : ZMod p) ≠ 0
      intro hz
      exact h₂ ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz))
  · exact distinct_prime_separator h
end Spriet.Converse.Grid

namespace Spriet.Compact12
open MeasureTheory Set
/-- Necessity in Spriet's Eq. (12), in contrapositive form. -/
theorem incomparable_obstructs_equation12
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (m : Measure G) [m.IsHaarMeasure] {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
    (H K : Subgroup G) (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (kc : IsCompact (K : Set G)) (ko : IsOpen (K : Set G)) (hk : ¬ H ≤ K) (kh : ¬ K ≤ H) :
    ∃ T ∈ positiveStates m b, T ∉ closure (convexHull ℝ (pureStates m b)) :=
  converse_of_canonical_prime_certificates Converse.Grid.all_prime_separators m b H K hc ho kc ko hk kh
end Spriet.Compact12
