module
public import Converse.PrimeTables
@[expose] public section

noncomputable section
open scoped Classical BigOperators
namespace Spriet.Converse
namespace EdgeTables
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def atom {X : Type*} [Fintype X] (i x : X) : ℝ := if x=i then Fintype.card X else 0
theorem atom_mean {X : Type*} [Fintype X] [Nonempty X] (i : X) : (𝔼 x, atom i x) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [atom,Fintype.card_ne_zero]

def pair (i k : A) (j l : B) (a : A) (b : B) : ℝ := (atom i a * atom j b + atom k a * atom l b)/2

def marginal {X : Type*} [Fintype X] (i j x : X) := (atom i x + atom j x)/2
omit [Nonempty A] in
theorem pair_row (i k : A) (j l : B) (a : A) : (𝔼 b, pair i k j l a b) = marginal i k a := by
  simp only [pair,marginal,← Finset.expect_div,Finset.expect_add_distrib,← Finset.mul_expect,atom_mean,mul_one]
omit [Nonempty B] in
theorem pair_col (i k : A) (j l : B) (b : B) : (𝔼 a, pair i k j l a b) = marginal j l b := by
  simp only [pair,marginal,← Finset.expect_div,Finset.expect_add_distrib,← Finset.expect_mul,atom_mean,one_mul]
theorem marginal_mean {X : Type*} [Fintype X] [Nonempty X] (i j : X) : (𝔼 x, marginal i j x) = 1 := by
  simp only [marginal,← Finset.expect_div,Finset.expect_add_distrib,atom_mean]
  norm_num

def binary (i k : A) (j l : B) : EdgeTables A B where
  ab := pair i k j l
  cb := pair i k j l
  cd := pair i k j l
  ad := pair i k l j
  ma := marginal i k
  mc := marginal i k
  mb := marginal j l
  md := marginal j l
  ab_row _ := pair_row ..
  ab_col _ := pair_col ..
  cb_row _ := pair_row ..
  cb_col _ := pair_col ..
  cd_row _ := pair_row ..
  cd_col _ := pair_col ..
  ad_row _ := pair_row ..
  ad_col d := (pair_col ..).trans (by simp [marginal,add_comm])
  a_total := marginal_mean ..
  c_total := marginal_mean ..
  b_total := marginal_mean ..
  d_total := marginal_mean ..

private theorem atom_nonneg {X : Type*} [Fintype X] (i x : X) : 0 ≤ atom i x := by
  unfold atom; split <;> positivity

theorem atom_symm {X : Type*} [Fintype X] (i x : X) : atom i x = atom x i := by
  by_cases e : x=i <;> simp [atom,e,Ne.symm]

theorem pair_pos (i k : A) (j l : B) (a : A) (b : B) :
    0 < pair i k j l a b ↔ a=i ∧ b=j ∨ a=k ∧ b=l := by
  have both (i : A) (j : B) : 0 < atom i a * atom j b ↔ a=i ∧ b=j := by
    by_cases x : a=i <;> by_cases y : b=j <;> simp [atom, x, y, Fintype.card_pos]
  have h₁ := mul_nonneg (atom_nonneg i a) (atom_nonneg j b)
  have h₂ := mul_nonneg (atom_nonneg k a) (atom_nonneg l b)
  rw [← both i j,← both k l,pair,div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  constructor
  · intro h; by_contra! hn; linarith
  · rintro (h|h) <;> linarith

omit [Nonempty A] [Nonempty B] in
theorem pair_nonneg (i k : A) (j l : B) (a : A) (b : B) : 0 ≤ pair i k j l a b := by
  exact div_nonneg (add_nonneg (mul_nonneg (atom_nonneg i a) (atom_nonneg j b))
    (mul_nonneg (atom_nonneg k a) (atom_nonneg l b))) (by norm_num)

variable {p : ℕ} [Fact p.Prime]
def diagonal : EdgeTables (ZMod p) (ZMod p) where
  ab a b := atom a b
  cb c b := atom c b
  cd c d := atom c d
  ad a d := atom (a+1) d
  ma _ := 1
  mb _ := 1
  mc _ := 1
  md _ := 1
  ab_row := atom_mean
  cb_row := atom_mean
  cd_row := atom_mean
  ad_row _ := atom_mean _
  ab_col b := by simp_rw [atom_symm _ b]; exact atom_mean b
  cb_col b := by simp_rw [atom_symm _ b]; exact atom_mean b
  cd_col d := by simp_rw [atom_symm _ d]; exact atom_mean d
  ad_col d := by
    have h (a : ZMod p) : atom (a+1) d = atom (d-1) a := by
      simp only [atom,eq_sub_iff_add_eq,eq_comm (a := d)]
    simpa only [h] using atom_mean (d-1)
  a_total := Fintype.expect_const _
  b_total := Fintype.expect_const _
  c_total := Fintype.expect_const _
  d_total := Fintype.expect_const _

end EdgeTables
end Spriet.Converse
