module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

namespace Spriet

/-- The finite interval classification needed to apply the finite KD theorem. -/
theorem finite_subgroup_chain {G : Type*} [Group G] [Finite G]
    (chain : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) :
    IsCyclic G ∧ (Nat.card G = 1 ∨ IsPrimePow (Nat.card G)) := by
  classical
  let := Fintype.ofFinite G
  constructor
  · obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset G)
      (fun g => Nat.card (Subgroup.zpowers g)) Finset.univ_nonempty
    refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, top_unique ?_⟩
    intro y _
    have hle : Subgroup.zpowers y ≤ Subgroup.zpowers x := by
      rcases chain (Subgroup.zpowers y) (Subgroup.zpowers x) with h | h
      · exact h
      · exact (Subgroup.eq_of_le_of_card_ge h (hx y (Finset.mem_univ y))).symm.le
    exact hle (Subgroup.mem_zpowers y)
  · by_cases h1 : Nat.card G = 1
    · exact Or.inl h1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    refine Or.inr (isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp, hpd⟩, ?_⟩)
    rintro q ⟨hq, hqd⟩
    let : Fact p.Prime := ⟨hp⟩
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hpd
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqd
    rcases chain (Subgroup.zpowers y) (Subgroup.zpowers x) with h | h
    · apply (Nat.prime_dvd_prime_iff_eq hq hp).mp
      simpa only [Nat.card_zpowers, hx, hy] using Subgroup.card_dvd_of_le h
    · apply Eq.symm
      apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
      simpa only [Nat.card_zpowers, hx, hy] using Subgroup.card_dvd_of_le h

/-- Every finite discrete quotient of a compact open subgroup in the ordered ambient group
is cyclic and has order one or a prime power. The full subgroup chain descends along the quotient. -/
theorem finite_quotient_of_compact_open {G Q : Type*} [Group G] [TopologicalSpace G]
    [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
      IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H)
    (V : Subgroup G) (hc : IsCompact (V : Set G)) (ho : IsOpen (V : Set G))
    (π : V →* Q) (hπ : Continuous π) (hsurj : Function.Surjective π) :
    IsCyclic Q ∧ (Nat.card Q = 1 ∨ IsPrimePow (Nat.card Q)) := by
  let : CompactSpace V := isCompact_iff_compactSpace.mp hc
  let liftSub := fun H : Subgroup Q => (H.comap π).map V.subtype
  have compactLift (H : Subgroup Q) : IsCompact (liftSub H : Set G) :=
    ((isClosed_discrete (H : Set Q)).preimage hπ).isCompact.image continuous_subtype_val
  have openLift (H : Subgroup Q) : IsOpen (liftSub H : Set G) :=
    ho.isOpenMap_subtype_val _ ((isOpen_discrete (H : Set Q)).preimage hπ)
  have descend {H K : Subgroup Q} (h : liftSub H ≤ liftSub K) : H ≤ K :=
    (Subgroup.comap_le_comap_of_surjective hsurj).mp
      ((Subgroup.map_le_map_iff_of_injective V.subtype_injective).mp h)
  apply finite_subgroup_chain
  intro H K
  exact (chain _ _ (compactLift H) (openLift H) (compactLift K) (openLift K)).imp descend descend

/-- For an open subgroup U of the compact open V, the actual quotient V/U has exactly
the geometry required by the finite prime-power theorem. -/
theorem compact_open_interval {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
      IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H)
    (V : Subgroup G) (hc : IsCompact (V : Set G)) (ho : IsOpen (V : Set G))
    (U : Subgroup V) (hu : IsOpen (U : Set V)) :
    Finite (V ⧸ U) ∧ IsCyclic (V ⧸ U) ∧
      (Nat.card (V ⧸ U) = 1 ∨ IsPrimePow (Nat.card (V ⧸ U))) := by
  let : CompactSpace V := isCompact_iff_compactSpace.mp hc
  let : DiscreteTopology (V ⧸ U) := QuotientGroup.discreteTopology hu
  let : Finite (V ⧸ U) := finite_of_compact_of_discrete
  exact ⟨inferInstance, finite_quotient_of_compact_open chain V hc ho (QuotientGroup.mk' U)
    QuotientGroup.continuous_mk QuotientGroup.mk_surjective⟩

end Spriet
