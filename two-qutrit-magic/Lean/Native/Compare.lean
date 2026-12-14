import R3.Product
import Gain

noncomputable section
namespace R3.Magic

/-- Magic values of products of individually normalized one-qutrit vectors. -/
def separableValues : Set ℝ :=
  {m | ∃ v w : Single, weight1 v = 1 ∧ weight1 w = 1 ∧ magic2 (tensor3 v w) = m}

theorem product_magic_max : IsGreatest separableValues (Real.log 4) := by
  obtain ⟨v,w,hv,hw,_,he⟩ := product_sharp
  refine ⟨⟨v,w,hv,hw,magic2_at_product_optimum he⟩, ?_⟩
  rintro m ⟨v',w',hv',hw',rfl⟩
  have h := magic2_le_of_purity_ge (by norm_num) (product_bound v' w' hv' hw')
  norm_num at h
  exact h

/-- An actually attained, rigorously bounded advantage over the product maximum.
No assumption about global optimality among entangled states is required. -/
theorem entanglement_advantage :
    ∃ (z : State) (m : ℝ), energy z = 1 ∧
      IsGreatest separableValues m ∧
      (∀ v w : Single, weight1 v = 1 → weight1 w = 1 → z ≠ tensor3 v w) ∧
      magic2 z = Real.log (81/17) ∧
      1261/100 < 100 * (magic2 z / m - 1) ∧
      100 * (magic2 z / m - 1) < 1262/100 := by
  obtain ⟨z,hz,e⟩ := attain3
  refine ⟨z,Real.log 4,hz,product_magic_max,?_,magic2_at_sharp e,?_⟩
  · intro v w hv hw eq
    rw [eq] at e
    linarith [product_bound v w hv hw]
  · rw [magic2_at_sharp e]
    exact gain_percent

end R3.Magic
#print axioms R3.Magic.product_magic_max
#print axioms R3.Magic.entanglement_advantage
