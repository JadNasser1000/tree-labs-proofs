module
public import Eq12.FiniteRows

@[expose] public section
noncomputable section
open scoped Classical ComplexConjugate
namespace Spriet.Eq12

variable {F : Type*} [CommGroup F] [Fintype F] [DecidableEq F]

/-- Annihilator in the algebraic character group of the finite block. -/
def annihilator (H : Subgroup F) : Subgroup (F →* Circle) where
  carrier := {γ | ∀ s ∈ H, γ s = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb s hs => by change a s * b s = 1; rw [ha _ hs,hb _ hs,one_mul]
  inv_mem' := fun {a} ha s hs => by change (a s)⁻¹ = 1; rw [ha _ hs,inv_one]

/-- The positive KD mass of every self-adjoint operator on a finite group with ordered
subgroups splits into nonnegative layers on subgroup-annihilator rectangles. -/
theorem finiteKD_layers (chain : ∀ H K : Subgroup F, H ≤ K ∨ K ≤ H)
    (B : FinOp F) (hs : B.adjoint = B)
    (hn : ∀ x γ, 0 ≤ (finiteKD B x γ).re ∧ (finiteKD B x γ).im = 0) :
    ∃ (H : Fin (Fintype.card F + 1) → Subgroup F) (g : Fin (Fintype.card F + 1) → F → (F →* Circle) → ℝ),
      (∀ i, periodic (H i) (annihilator (H i)) (g i)) ∧ (∀ i x γ, 0 ≤ g i x γ) ∧
      (∀ x γ, ∑ i, g i x γ = (finiteKD B x γ).re) := by
  let I := Fin (Fintype.card F + 1)
  let H (i : I) := sSup {K : Subgroup F | Nat.card K ≤ i.val}
  have hmono : Monotone H := by
    intro i j hij
    apply sSup_le_sSup
    intro L hL
    exact (show Nat.card L ≤ i.val from hL).trans (show i.val ≤ j.val from hij)
  have hanti : Antitone (fun i : I => annihilator (H i)) := fun _ _ h _ ht s hmem => ht s (hmono h hmem)
  let Z (d : F) := Subgroup.zpowers d
  let lev (d : F) : I := ⟨Nat.card (Z d), by
    have h := Nat.card_le_card_of_injective (Subtype.val : Z d → F) Subtype.val_injective
    simpa only [Nat.card_eq_fintype_card,Nat.lt_succ_iff] using h⟩
  have hz (d : F) : H (lev d) = Z d := by
    apply le_antisymm (sSup_le ?_) (le_sSup (show Z d ∈ {K : Subgroup F | Nat.card K ≤ (lev d).val} from (show Nat.card (Z d) ≤ Nat.card (Z d) from le_rfl)))
    intro K hk
    rcases chain K (Z d) with h | h
    · exact h
    · exact (Subgroup.eq_of_le_of_card_ge h hk).ge
  have hr (x γ) : conj (finiteKD B x γ) = finiteKD B x γ := by
    apply Complex.ext <;> simp [(hn x γ).2]
  let term (d x : F) (γ : F →* Circle) :=
    (((Fintype.card F : ℂ)⁻¹ * (entry B x d * (γ d : ℂ))).re)
  let f (i : I) (x : F) (γ : F →* Circle) := ∑ d, if lev d = i then term d x γ else 0
  have hsum (x γ) : ∑ i, f i x γ = (finiteKD B x γ).re := by
    unfold f
    rw [Finset.sum_comm,finiteKD_rows,Finset.mul_sum,Complex.re_sum]
    simp [term]
  have hf (i : I) : periodic (H i) (annihilator (H i)) (f i) := by
    constructor
    · intro x γ s hmem
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : lev d = i
      · subst i
        rw [hz] at hmem
        simp only [ite_true,term,entry_period hs hr d x s hmem]
      · simp [h]
    · intro x γ t ht
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : lev d = i
      · subst i
        have hd : t d = 1 := ht d ((hz d).symm ▸ Subgroup.mem_zpowers d)
        simp [term,hd]
      · simp [h]
  obtain ⟨g,hp,hg,hsumg⟩ := periodic_cone (Fintype.card F) H (fun i => annihilator (H i)) hmono hanti f hf
    (fun x γ => (hsum x γ).symm ▸ (hn x γ).1)
  exact ⟨H,g,hp,hg,fun x γ => (hsumg x γ).trans (hsum x γ)⟩

end Spriet.Eq12
