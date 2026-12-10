module
public import Converse.PrimeSection
public import Converse.Transfer
@[expose] public section
noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped Classical Topology
namespace Spriet.Eq12

theorem incomparable_prime_pair {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (H K : Subgroup G)
    (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (kc : IsCompact (K : Set G)) (ko : IsOpen (K : Set G))
    (hk : ¬ H ≤ K) (kh : ¬ K ≤ H) :
    let N := H ⊓ K
    IsCompact (N : Set G) ∧ IsOpen (N : Set G) ∧
      ∃ W : Subgroup G, N ≤ W ∧ IsCompact (W : Set G) ∧ IsOpen (W : Set G) ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
          Nonempty (Block N W ≃* Multiplicative (ZMod p × ZMod q)) := by
  obtain ⟨hnc,hno,W,hnw,hwc,hwo,a,b,hp,hq,⟨e⟩⟩ :=
    incomparable_prime_section H K hc ho kc ko hk kh
  let P := Subgroup.zpowers a
  let Q := Subgroup.zpowers b
  have hp' : (Nat.card P).Prime := by simpa [P,Nat.card_zpowers] using hp
  have hq' : (Nat.card Q).Prime := by simpa [Q,Nat.card_zpowers] using hq
  let i := (zmodCyclicMulEquiv (G := P) inferInstance).symm
  let j := (zmodCyclicMulEquiv (G := Q) inferInstance).symm
  exact ⟨hnc,hno,W,hnw,hwc,hwo,Nat.card P,Nat.card Q,hp',hq',
    ⟨(e.trans (i.prodCongr j)).trans (MulEquiv.prodMultiplicative _ _).symm⟩⟩
end Spriet.Eq12

namespace Spriet.Compact12
open Eq12
universe u
/-- The one finite input left by the reduction. These are homogeneous, centered
witness inequalities, so zero and subnormalized compressions are admissible. -/
def HasFiniteSeparator (F : Type u) [CommGroup F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ B ∈ finiteStates (F := F), ∃ L : FinOp F →L[ℝ] ℝ, 0 < L B ∧
    ∀ v : EuclideanSpace ℂ F,
      (∀ i γ, 0 ≤ (finiteKD (rankOne ℂ v v) i γ).re ∧ (finiteKD (rankOne ℂ v v) i γ).im = 0) →
      L (rankOne ℂ v v) ≤ 0

/-- Finite certificates for all prime pairs would give the contrapositive of
necessity on every second-countable LCA group. The finite input is a parameter. -/
theorem converse_of_prime_pair_certificates
    (cert : ∀ (F : Type u) [CommGroup F] [Fintype F] [DecidableEq F]
      (p q : ℕ), p.Prime → q.Prime → (F ≃* Multiplicative (ZMod p × ZMod q)) → HasFiniteSeparator F)
    {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (m : Measure G) [m.IsHaarMeasure]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m)) (H K : Subgroup G)
    (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (kc : IsCompact (K : Set G)) (ko : IsOpen (K : Set G))
    (hk : ¬ H ≤ K) (kh : ¬ K ≤ H) :
    ∃ T ∈ positiveStates m b, T ∉ closure (convexHull ℝ (pureStates m b)) := by
  obtain ⟨nc,no,W,nw,wc,wo,p,q,hp,hq,⟨e⟩⟩ := incomparable_prime_pair H K hc ho kc ko hk kh
  let N := H ⊓ K
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Fintype (Block N W) := Fintype.ofEquiv _ e.symm.toEquiv
  obtain ⟨B,hB,L,hgap,hcone⟩ := cert (Block N W) p q hp hq e
  exact block_witness_obstructs_equation12 m N W nc no wc wo b nw B hB L hgap hcone
end Spriet.Compact12
