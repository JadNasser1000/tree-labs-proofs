module
public import BellCutoff.GridWitness
public import BellCutoff.CylinderWitness
public import BellCutoff.Tables
@[expose] public section
namespace BellCutoff
open Outcomes
noncomputable section

/-- A fully specified finite Bell scenario. Its behavior is a full conditional
probability table from finite mixtures of projective Bell-state strategies.
Any number of unused Bob outcomes can be adjoined to the two active outcomes. -/
def Attained (X K A B : Nat) : Prop :=
  ∃ (I Y D C : Type) (_ : Fintype I) (_ : Fintype Y) (_ : Fintype D) (_ : Fintype C)
    (_ : DecidableEq D) (_ : DecidableEq C),
    Nat.card I = X ∧ Nat.card Y = K ∧ Nat.card D = A ∧ Nat.card C = B ∧
    ∃ p : Table I Y D C, p ∈ Quantum ∧ p ∉ Local ∧ ∀ d : Y, restrict (d:=d) p ∈ Local

/-- The sharp number of Bob settings is attained by a quantum behavior for
every finite X, A, B ≥ 2. Deleting any one Bob setting restores locality. -/
theorem quantum_setting_cutoff (X A B : Nat) (hx : 2 ≤ X) (ha : 2 ≤ A) (hb : 2 ≤ B) :
    Attained X (A^X - X*(A-1)) A B := by
  obtain ⟨a,rfl⟩ : ∃ a, A = a+2 := ⟨A-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, B = b+2 := ⟨B-2,by omega⟩
  have bs : Nat.card (Bool ⊕ Fin b) = b+2 := by simp [Nat.card_eq_fintype_card]; omega
  by_cases two : X=2
  · subst X
    obtain ⟨p,hq,hn,hd⟩ := TwoAlice.coordinate_cutoff a
    have phys := Realize.physical_cutoff (E:=Fin b) (TwoAlice.code a) false none p hq hn hd
    refine ⟨Bool,TwoAlice.Setting a,Option (TwoAlice.L a),Bool ⊕ Fin b,
      inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      by simp,?_,?_,bs,phys⟩
    · simpa [Nat.card_eq_fintype_card] using TwoAlice.setting_count a
    · simp [Nat.card_eq_fintype_card,TwoAlice.L,TwoAlice.NonzeroLabel]
  · obtain ⟨n,rfl⟩ : ∃ n, X=n+3 := ⟨X-3,by omega⟩
    classical
    obtain ⟨p,hq,hn,hd⟩ := ManyAlice.coordinate_cutoff n a
    have phys := Realize.physical_cutoff (E:=Fin b) (ManyAlice.code a)
      (0:Partition.X n) (Sum.inl 0 : Partition.Cell n a) p hq hn hd
    refine ⟨Partition.X n,Partition.Cell n a,Partition.A a,Bool ⊕ Fin b,
      inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      by simp [Partition.X],?_,by simp [Partition.A],bs,phys⟩
    simpa using Partition.cell_card n a

end
end BellCutoff
