module
public import Spriet.IncidenceSynthesis
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace Spriet.Compact12
variable {G : Type*} [CommGroup G] [TopologicalSpace G]
def windowChain : Prop := ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
    IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H

theorem cofinal_windows [SecondCountableTopology G] (W : OpenWindows G) (chain : windowChain (G := G)) :
    ∃ U V : ℕ → OpenWindows G, U 0 = W ∧ V 0 = W ∧ Antitone (fun n => (U n).1) ∧
      Monotone (fun n => (V n).1) ∧ (∀ n, (U n).1 ≤ (V n).1) ∧
      ∀ H : OpenWindows G, ∃ n, (U n).1 ≤ H.1 ∧ H.1 ≤ (V n).1 := by
  let : Nonempty (OpenWindows G) := ⟨W⟩
  let : Countable (OpenWindows G) := countable_openWindows
  obtain ⟨f,hf⟩ := exists_surjective_nat (OpenWindows G)
  let lo (A B : OpenWindows G) := if A.1 ≤ B.1 then A else B
  let hi (A B : OpenWindows G) := if A.1 ≤ B.1 then B else A
  have bounds (A B : OpenWindows G) : (lo A B).1 ≤ A.1 ∧ (lo A B).1 ≤ B.1 ∧
      A.1 ≤ (hi A B).1 ∧ B.1 ≤ (hi A B).1 := by
    by_cases h : A.1 ≤ B.1
    · simp only [lo,hi,ite_eq_left h]
      exact ⟨le_rfl,h,h,le_rfl⟩
    · have k := (chain A.1 B.1 A.2.1 A.2.2 B.2.1 B.2.2).resolve_left h
      simp only [lo,hi,ite_eq_right h]
      exact ⟨k,le_rfl,le_rfl,k⟩
  let U : ℕ → OpenWindows G := Nat.rec W (fun n prev => lo prev (f n))
  let V : ℕ → OpenWindows G := Nat.rec W (fun n prev => hi prev (f n))
  have hu : Antitone (fun n => (U n).1) := antitone_nat_of_succ_le fun n => (bounds (U n) (f n)).1
  have hv : Monotone (fun n => (V n).1) := monotone_nat_of_le_succ fun n => (bounds (V n) (f n)).2.2.1
  refine ⟨U,V,rfl,rfl,hu,hv,fun n => (hu (Nat.zero_le n)).trans (hv (Nat.zero_le n)),?_⟩
  intro H
  obtain ⟨n,rfl⟩ := hf H
  exact ⟨n+1,(bounds (U n) (f n)).2.1,(bounds (V n) (f n)).2.2.2⟩
end Spriet.Compact12
