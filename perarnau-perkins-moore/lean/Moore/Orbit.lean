module
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace Moore

abbrev Layer := Fin 13
abbrev Block := Fin 7
abbrev Mask := Fin 128
abbrev Choice := Mask × Mask
abbrev Incidence := Block → Block → List Layer

/-- In layer t the two seven-bit masks select point and line vertices, respectively.
An offset d describes the edge from point (i,t) to line (j,t+d). -/
def Independent (r : Incidence) (s : Layer → Choice) : Prop :=
  ∀ t i j d, d ∈ r i j → (s t).1.val.testBit i → ¬ ((s (t+d)).2.val.testBit j)

abbrev Config (r : Incidence) := {s // Independent r s}

/-- Independent choices in the 7-by-7 graph of point and line orbits. -/
def Small (r : Incidence) (p : Choice) : Prop :=
  ∀ i j : Block, p.1.val.testBit i → p.2.val.testBit j → r i j = []

instance (r : Incidence) : DecidablePred (Small r) := fun _ => inferInstanceAs (Decidable (∀ _ _, _))

instance (r : Incidence) : AddAction Layer (Config r) where
  vadd k s := ⟨fun t => s.val (k+t), by
    intro t i j d hd hp
    simpa [add_assoc] using s.property (k+t) i j d hd hp⟩
  zero_vadd s := by apply Subtype.ext; funext t; change s.val (0+t) = s.val t; rw [zero_add]
  add_vadd k l s := by apply Subtype.ext; funext t; change s.val (k+l+t) = s.val (l+(k+t)); ac_rfl

def fixedEquiv (r : Incidence) :
    AddAction.fixedPoints Layer (Config r) ≃ {p // Small r p} where
  toFun s := ⟨s.val.val 0, by
    intro i j hp hl
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    have eqv := congrArg (fun a : Config r => a.val 0) (s.property d)
    change s.val.val (d + 0) = s.val.val 0 at eqv
    simp only [add_zero] at eqv
    have hi := s.val.property 0 i j d hd hp
    simp [zero_add, eqv, hl] at hi⟩
  invFun p := ⟨⟨fun _ => p.val, by
    intro t i j d hd hp hl
    simp [p.property i j hp hl] at hd⟩, fun _ => rfl⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    funext t
    have h := congrArg (fun a : Config r => a.val 0) (s.property t)
    change s.val.val (t+0) = s.val.val 0 at h
    simpa only [add_zero] using h.symm
  right_inv _ := rfl

theorem count_modEq (r : Incidence) :
    Nat.card (Config r) ≡ Nat.card {p // Small r p} [MOD 13] := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h : IsAddPGroup 13 Layer := IsAddPGroup.of_card (n := 1) (by simp)
  simpa only [Nat.card_congr (fixedEquiv r)] using h.card_modEq_card_fixedPoints (Config r)

end Moore
