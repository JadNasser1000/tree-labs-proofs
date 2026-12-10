module
public import Converse.PrimeGeometry
public import Mathlib.Algebra.Order.BigOperators.Expect
@[expose] public section

namespace Spriet.Converse
open scoped BigOperators
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- Scaled pair probabilities and their consistent one-label means. -/
structure EdgeTables (A B : Type*) [Fintype A] [Fintype B] where
  ab : A → B → ℝ
  cb : A → B → ℝ
  cd : A → B → ℝ
  ad : A → B → ℝ
  ma : A → ℝ
  mb : B → ℝ
  mc : A → ℝ
  md : B → ℝ
  ab_row a : (𝔼 b, ab a b) = ma a
  ab_col b : (𝔼 a, ab a b) = mb b
  cb_row c : (𝔼 b, cb c b) = mc c
  cb_col b : (𝔼 c, cb c b) = mb b
  cd_row c : (𝔼 d, cd c d) = mc c
  cd_col d : (𝔼 c, cd c d) = md d
  ad_row a : (𝔼 d, ad a d) = ma a
  ad_col d : (𝔼 a, ad a d) = md d
  a_total : (𝔼 a, ma a) = 1
  b_total : (𝔼 b, mb b) = 1
  c_total : (𝔼 c, mc c) = 1
  d_total : (𝔼 d, md d) = 1

noncomputable def EdgeTables.weight (t : EdgeTables A B) (a : A) (b : B) (c : A) (d : B) : ℝ :=
  t.ab a b + t.cb c b + t.cd c d + t.ad a d - t.ma a - t.mb b - t.mc c - t.md d + 1

theorem EdgeTables.coordinate_averages (t : EdgeTables A B) (a c : A) (b d : B) :
    (𝔼 i, 𝔼 j, t.weight a b i j) = t.ab a b ∧
    (𝔼 i, 𝔼 j, t.weight i b c j) = t.cb c b ∧
    (𝔼 i, 𝔼 j, t.weight i j c d) = t.cd c d ∧
    (𝔼 i, 𝔼 j, t.weight a j i d) = t.ad a d := by
  simp only [weight,Finset.expect_add_distrib,Finset.expect_sub_distrib,Fintype.expect_const,
    t.ab_row,t.ab_col,t.cb_row,t.cb_col,t.cd_row,t.cd_col,t.ad_row,t.ad_col,
    t.a_total,t.b_total,t.c_total,t.d_total]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- The frustrated four-cycle forces some zero edge at each phase cell,
independently of the ambient alphabets. -/
theorem binary_edge_cover {X Y : Type*} {x₀ x₁ : X} {y₀ y₁ : Y}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) (a c : X) (b d : Y) :
    let same := fun x y => x=x₀ ∧ y=y₀ ∨ x=x₁ ∧ y=y₁
    let flip := fun x y => x=x₀ ∧ y=y₁ ∨ x=x₁ ∧ y=y₀
    ¬ (same a b ∧ same c b ∧ same c d ∧ flip a d) := by
  dsimp
  rintro ⟨h₁,h₂,h₃,h₄⟩
  rcases h₁ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind

theorem odd_edge_cover {p : ℕ} [Fact p.Prime] (a b c d : ZMod p) :
    ¬ (a=b ∧ c=b ∧ c=d ∧ d=a+1) := by
  rintro ⟨rfl,rfl,rfl,h⟩
  exact one_ne_zero (add_eq_left.mp h.symm)

/-- Exactly the two line intersections in the odd-prime score formula.
At least one has a unique solution and hence contributes one to the score. -/
theorem odd_line_intersections {p : ℕ} [Fact p.Prime] (hodd : (2 : ZMod p) ≠ 0)
    (s t u : ZMod p) :
    1 ≤ (Finset.univ.filter (fun a : ZMod p => (1-s)*a=t)).card +
        (Finset.univ.filter (fun d : ZMod p => (1+s)*d=u)).card := by
  by_cases h : 1-s = 0
  · have k : 1+s ≠ 0 := by
      have hs := sub_eq_zero.mp h
      rw [← hs,← one_add_one_eq_two] at *
      exact hodd
    have z : (u/(1+s)) ∈ Finset.univ.filter (fun d : ZMod p => (1+s)*d=u) := by
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      field_simp
    have := Finset.card_pos.mpr ⟨_,z⟩
    omega
  · have z : (t/(1-s)) ∈ Finset.univ.filter (fun a : ZMod p => (1-s)*a=t) := by
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      field_simp
    have := Finset.card_pos.mpr ⟨_,z⟩
    omega
end Spriet.Converse
