module
public import Converse.GridScores
@[expose] public section

noncomputable section
open scoped Classical BigOperators
open Spriet.Eq12
namespace Spriet.Converse.Grid
variable {p : ℕ} [Fact p.Prime]

private theorem count_avg {X : Type*} [Fintype X] [Nonempty X] (r : X → Prop) [DecidablePred r] :
    (𝔼 x, (if r x then (Fintype.card X : ℝ) else 0)) = ((Finset.univ.filter r).card : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter]
  simp [Fintype.card_ne_zero]

private theorem interchange {A B D : Type*} [Fintype A] [Fintype B] [Fintype D] (f : A → B → D → ℝ) :
    (∑ a, ∑ b, ∑ d, f a b d) = ∑ d, ∑ a, ∑ b, f a b d := by
  calc
    _ = ∑ a, ∑ d, ∑ b, f a b d := by
      apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem line_score (w : ZMod p → ZMod p → ZMod p → ZMod p → ℝ) (H : Subgroup (Grid p p))
    (s : ZMod p) (shape : ∀ a b, point a b ∈ H ↔ b=s*a) (a₀ b₀ c₀ d₀ : ZMod p) :
    score w (packetProjector H (point a₀ b₀) (chi c₀ d₀)) =
      𝔼 a, 𝔼 d, w a (s*a+(b₀-s*a₀)) ((c₀+s*d₀)-s*d) d := by
  rw [packet_score]
  have eqn (a b c d : ZMod p) :
      (point a₀ b₀)⁻¹*point a b ∈ H ∧ chi c d * (chi c₀ d₀)⁻¹ ∈ annihilator H ↔
        b=s*a+(b₀-s*a₀) ∧ c=(c₀+s*d₀)-s*d := by
    rw [inv_mul_point,chi_div,shape,line_annihilator H s shape]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> first | linear_combination h | linear_combination k
  simp_rw [eqn]
  let f := fun a d => w a (s*a+(b₀-s*a₀)) ((c₀+s*d₀)-s*d) d
  have e (a : ZMod p) :
      (∑ b, ∑ c, ∑ d, if b=s*a+(b₀-s*a₀) ∧ c=(c₀+s*d₀)-s*d then w a b c d / ((p*p : ℕ) : ℝ) else 0) =
      ∑ d, f a d / ((p*p : ℕ) : ℝ) := by
    rw [interchange]
    simp [ite_and,Finset.sum_ite_irrel,f]
  simp_rw [e]
  simpa only [ZMod.card,Nat.cast_mul] using grid_average f

theorem odd_line_score_nonneg (hodd : (2 : ZMod p) ≠ 0) (s t u : ZMod p) (hs : s ≠ 0) :
    0 ≤ 𝔼 a, 𝔼 d, (EdgeTables.diagonal (p := p)).weight a (s*a+t) (u-s*d) d := by
  let cell := @EdgeTables.atom (ZMod p) _
  have mean (i : ZMod p) : (𝔼 j, cell i j) = 1 := by
    rw [Fintype.expect_eq_sum_div_card]; simp [cell,EdgeTables.atom]
  have changevar (j : ZMod p) : (𝔼 a, cell j (s*a+t)) = 1 := by
    have bij : Function.Bijective (fun a : ZMod p => s*a+t) :=
      (Equiv.addRight t).bijective.comp (Equiv.mulLeft₀ s hs).bijective
    exact (Fintype.expect_bijective _ bij _ _ fun _ => rfl).trans (mean j)
  have cross : (𝔼 a, 𝔼 d, cell (u-s*d) (s*a+t)) = 1 := by
    rw [Finset.expect_comm]
    simp only [changevar,Fintype.expect_const]
  have pos (a : ZMod p) : cell a (s*a+t) = if (1-s)*a=t then (Fintype.card (ZMod p) : ℝ) else 0 := by
    have iff : s*a+t=a ↔ (1-s)*a=t := by constructor <;> intro h <;> linear_combination -h
    simp only [cell,EdgeTables.atom,iff]
  have freq (d : ZMod p) : cell (u-s*d) d = if (1+s)*d=u then (Fintype.card (ZMod p) : ℝ) else 0 := by
    have iff : d=u-s*d ↔ (1+s)*d=u := by constructor <;> intro h <;> linear_combination h
    simp only [cell,EdgeTables.atom,iff]
  let A := (Finset.univ.filter (fun a : ZMod p => (1-s)*a=t)).card
  let B := (Finset.univ.filter (fun d : ZMod p => (1+s)*d=u)).card
  have hA : (𝔼 a, cell a (s*a+t)) = (A : ℝ) := by
    simp_rw [pos]
    exact count_avg (fun a : ZMod p => (1-s)*a=t)
  have hB : (𝔼 d, cell (u-s*d) d) = (B : ℝ) := by
    simp_rw [freq]
    exact count_avg (fun d : ZMod p => (1+s)*d=u)
  have hAB : (1:ℝ) ≤ (A:ℝ)+(B:ℝ) := by exact_mod_cast odd_line_intersections hodd s t u
  change 0 ≤ (𝔼 a, 𝔼 d, (cell a (s*a+t) + cell (u-s*d) (s*a+t) + cell (u-s*d) d + cell (a+1) d - 1 - 1 - 1 - 1 + 1))
  simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,Fintype.expect_const,mean,cross,hA,hB]
  linarith

end Spriet.Converse.Grid
