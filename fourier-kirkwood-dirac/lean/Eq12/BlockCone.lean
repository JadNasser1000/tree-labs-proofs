module
public import Eq12.FiniteStates

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Spriet.Eq12
universe u
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G))
  (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

include uo vc vo in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
/-- The whole finite quotient subgroup lattice inherits the ambient ordering. -/
theorem block_chain (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
    IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H) (H K : Subgroup (Block U V)) :
    H ≤ K ∨ K ≤ H := by
  let : CompactSpace V := isCompact_iff_compactSpace.mp vc
  let : DiscreteTopology (Block U V) := QuotientGroup.discreteTopology (uo.preimage (continuous_subtype_val (p := fun x => x ∈ V)))
  let π := QuotientGroup.mk' (U.subgroupOf V)
  let L (T : Subgroup (Block U V)) := (T.comap π).map V.subtype
  have hc (T) : IsCompact (L T : Set G) :=
    ((isClosed_discrete (T : Set (Block U V))).preimage QuotientGroup.continuous_mk).isCompact.image continuous_subtype_val
  have ho (T) : IsOpen (L T : Set G) :=
    vo.isOpenMap_subtype_val _ ((isOpen_discrete (T : Set (Block U V))).preimage QuotientGroup.continuous_mk)
  have desc {S T} (h : L S ≤ L T) : S ≤ T :=
    (Subgroup.comap_le_comap_of_surjective (f := π) QuotientGroup.mk_surjective).mp
      ((Subgroup.map_le_map_iff_of_injective V.subtype_injective).mp h)
  exact (chain _ _ (hc H) (ho H) (hc K) (ho K)).imp desc desc

variable [Fintype (Block U V)]
/-- A concrete compressed positive ambient operator is a finite nonnegative combination
of quotient packet projectors, with no normalization of the block trace required. -/
theorem compressed_packet_cone (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
    IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H)
    (hUV : U ≤ V) (A : HSOperators m b) (ha : (hsUnderlying b A).IsPositive)
    (hA : ∀ᵐ z ∂m.prod (windowDualMeasure m V vc vo),
      0 ≤ (windowOperatorKD m V vc vo sep b A z).re ∧ (windowOperatorKD m V vc vo sep b A z).im = 0) :
    ∃ (J : Type u) (_ : Fintype J) (w : J → ℝ) (H : J → Subgroup (Block U V))
      (a : J → Block U V) (η : J → (Block U V →* Circle)),
      (∀ j, 0 ≤ w j) ∧ compress m U V uc uo b hUV A = ∑ j, w j • packetProjector (H j) (a j) (η j) := by
  apply finite_packet_cone (block_chain U V uo vc vo chain)
  · exact (ha.adjoint_conj (lift m U V uc uo hUV).toContinuousLinearMap).isSelfAdjoint
  · exact finiteKD_compress_positive m U V uc uo vc vo sep b hUV A hA

end Spriet.Eq12
