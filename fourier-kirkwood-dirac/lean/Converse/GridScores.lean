module
public import Converse.GridGeometry
public import Converse.ConcreteTables
@[expose] public section

noncomputable section
open scoped BigOperators Classical
open Spriet.Eq12
namespace Spriet.Converse.Grid
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem grid_average {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    (∑ a, ∑ b, f a b / ((Fintype.card A : ℝ)*Fintype.card B)) = 𝔼 a, 𝔼 b, f a b := by
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  ring

theorem axis_score (t : EdgeTables (ZMod p) (ZMod q)) (H : Subgroup (Grid p q)) (u v : Prop)
    (shape : ∀ a b, point a b ∈ H ↔ (u ∨ a=0) ∧ (v ∨ b=0))
    (a₀ c₀ : ZMod p) (b₀ d₀ : ZMod q) :
    score t.weight (packetProjector H (point a₀ b₀) (chi c₀ d₀)) =
      if u then (if v then t.cd c₀ d₀ else t.cb c₀ b₀) else (if v then t.ad a₀ d₀ else t.ab a₀ b₀) := by
  rw [packet_score]
  have eqn (a c : ZMod p) (b d : ZMod q) :
      (point a₀ b₀)⁻¹ * point a b ∈ H ∧ chi c d * (chi c₀ d₀)⁻¹ ∈ annihilator H ↔
      ((u ∨ a=a₀) ∧ (v ∨ b=b₀)) ∧ ((u → c=c₀) ∧ (v → d=d₀)) := by
    rw [inv_mul_point,chi_div,shape,axis_annihilator H shape]
    simp only [sub_eq_zero]
  simp_rw [eqn]
  have avg := t.coordinate_averages a₀ c₀ b₀ d₀
  have f (f : ZMod p → ZMod q → ℝ) : (∑ a, ∑ b, f a b / ((p*q : ℕ) : ℝ)) = 𝔼 a, 𝔼 b, f a b := by
    simpa only [ZMod.card,Nat.cast_mul] using grid_average f
  by_cases hu : u <;> by_cases hv : v
  · simp [hu,hv,ite_and,Finset.sum_ite_irrel]
    simpa only [Nat.cast_mul] using (f (fun a b => t.weight a b c₀ d₀)).trans avg.2.2.1
  · simp [hu,hv,ite_and,Finset.sum_ite_irrel]
    simpa only [Nat.cast_mul] using (f (fun a d => t.weight a b₀ c₀ d)).trans avg.2.1
  · simp [hu,hv,ite_and,Finset.sum_ite_irrel]
    rw [Finset.sum_comm]
    simpa only [Nat.cast_mul] using (f (fun c b => t.weight a₀ b c d₀)).trans avg.2.2.2
  · simp [hu,hv,ite_and,Finset.sum_ite_irrel]
    simpa only [Nat.cast_mul] using (f (fun c d => t.weight a₀ b₀ c d)).trans avg.1

end Spriet.Converse.Grid
