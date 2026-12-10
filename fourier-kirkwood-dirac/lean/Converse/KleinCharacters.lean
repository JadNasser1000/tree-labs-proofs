module
public import Converse.KleinData
public import Eq12.FiniteStates
@[expose] public section

namespace Spriet.Converse.Klein
open scoped Classical ComplexConjugate
abbrev Bits := Multiplicative (Fin 2 × Fin 2)
def enum : I ≃ Bits := (@finProdFinEquiv 2 2).symm.trans Multiplicative.ofAdd

private theorem character_unit (i k : I) : ‖(H i k : ℂ)‖ = 1 := by
  fin_cases i <;> fin_cases k <;> norm_num [H]

private theorem table_mul : ∀ i j k : I,
    H (enum.symm (enum i * enum j)) k = H i k * H j k := by decide

noncomputable def character (k : I) : Bits →* Circle where
  toFun x := ⟨(H (enum.symm x) k : ℂ), by exact mem_sphere_zero_iff_norm.mpr (character_unit _ _)⟩
  map_one' := by
    apply Subtype.ext
    change (H (enum.symm 1) k : ℂ) = 1
    have h : H (enum.symm 1) k = 1 := by fin_cases k <;> decide
    simp [h]
  map_mul' := by
    intro x y
    obtain ⟨i,rfl⟩ := enum.surjective x
    obtain ⟨j,rfl⟩ := enum.surjective y
    apply Subtype.ext
    change (H (enum.symm (enum i * enum j)) k : ℂ) =
      (H (enum.symm (enum i)) k : ℂ) * (H (enum.symm (enum j)) k : ℂ)
    simp [table_mul]

theorem character_column (i k : I) : (character k (enum i) : ℂ) = (H i k : ℂ) := by
  change (H (enum.symm (enum i)) k : ℂ) = _
  rw [Equiv.symm_apply_apply]

private theorem eval_pm (γ : Bits →* Circle) (j : I) :
    (γ (enum j) : ℂ) = 1 ∨ (γ (enum j) : ℂ) = -1 := by
  have h : ∀ j : I, enum j * enum j = 1 := by decide
  apply sq_eq_one_iff.mp
  change (γ (enum j) : ℂ) ^ 2 = 1
  rw [sq,← Circle.coe_mul,← map_mul,h,map_one,Circle.coe_one]

theorem every_character (γ : Bits →* Circle) : ∃ k, γ = character k := by
  have e0 : enum 0 = 1 := by decide
  have e3 : enum 3 = enum 1 * enum 2 := by decide
  have h0 : (γ (enum 0) : ℂ) = 1 := by rw [e0,map_one,Circle.coe_one]
  have h3 : (γ (enum 3) : ℂ) = (γ (enum 1) : ℂ) * (γ (enum 2) : ℂ) := by rw [e3,map_mul,Circle.coe_mul]
  have identify (k : I) (h : ∀ i, (γ (enum i) : ℂ) = (H i k : ℂ)) : γ = character k := by
    apply MonoidHom.ext
    intro x
    obtain ⟨i,rfl⟩ := enum.surjective x
    exact Subtype.ext ((h i).trans (character_column i k).symm)
  rcases eval_pm γ 1 with h1|h1 <;> rcases eval_pm γ 2 with h2|h2
  · exact ⟨0, identify 0 (by intro i; fin_cases i <;> norm_num [H,h0,h3,h1,h2])⟩
  · exact ⟨2, identify 2 (by intro i; fin_cases i <;> norm_num [H,h0,h3,h1,h2])⟩
  · exact ⟨1, identify 1 (by intro i; fin_cases i <;> norm_num [H,h0,h3,h1,h2])⟩
  · exact ⟨3, identify 3 (by intro i; fin_cases i <;> norm_num [H,h0,h3,h1,h2])⟩
end Spriet.Converse.Klein
