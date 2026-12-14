import R3.Product
open Finset
namespace R3.Magic

theorem product_minimum :
    IsLeast {x : ℝ | ∃ v w : Single, weight1 v = 1 ∧ weight1 w = 1 ∧
        purity (tensor3 v w) = x} (1/4) := by
  obtain ⟨v,w,hv,hw,_,he⟩ := product_sharp
  refine ⟨⟨v,w,hv,hw,he⟩,?_⟩
  rintro _ ⟨u,t,hu,ht,rfl⟩
  exact product_bound u t hu ht

theorem minimizing_entangled {z : State} (hz : minimum z) (v w : Single)
    (hv : weight1 v = 1) (hw : weight1 w = 1) : z ≠ tensor3 v w := by
  rintro rfl
  obtain ⟨u,hu,_,_,hs⟩ := product_not_optimal v w hv hw
  exact (not_lt_of_ge (hz.2 u hu)) hs

theorem claim_iff_least : QutritClaim ↔
    IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ purity z = x} (17/81) := by
  constructor
  · intro h
    refine ⟨attain3,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz
  · exact fun h z hz => h.2 ⟨z,hz,rfl⟩

/-- A test for a subset of nonidentity labels. No symmetry assumption. -/
theorem deviation_bound (z : State) (hz : energy z = 1) (s : Finset (QP × QP))
    (h0 : 0 ∉ s) (h : 8/81 ≤ ∑ w ∈ s, (spectrum z w - 1/9)^2) :
    17/81 ≤ purity z := by
  let t := univ.erase (0 : QP × QP)
  have hst : s ⊆ t := by
    intro i hi
    exact mem_erase.mpr ⟨fun hi0 => h0 (hi0 ▸ hi),mem_univ i⟩
  have hf : 8/81 ≤ ∑ w ∈ t, (spectrum z w - 1/9)^2 :=
    h.trans (sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => sq_nonneg _))
  have eq (u : QP × QP → ℝ) : ∑ i ∈ t, u i = (∑ i, u i) - u 0 :=
    eq_sub_of_add_eq (sum_erase_add _ u (mem_univ _))
  rw [eq] at hf
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_prod, ZMod.card, weyl_mass z hz,
    spectrum_zero z hz] at hf
  unfold purity
  norm_num [QP,Point,Fintype.card_prod,ZMod.card] at hf ⊢
  linarith

theorem eight_zeros (z : State) (hz : energy z = 1) (s : Finset (QP × QP))
    (h0 : 0 ∉ s) (hc : 8 ≤ s.card) (hs : ∀ w ∈ s, spectrum z w = 0) :
    17/81 ≤ purity z := by
  apply deviation_bound z hz s h0
  rw [sum_congr (s₂ := s) (g := fun _ => ((0 : ℝ) - 1/9)^2) rfl
    (fun w hw => by rw [hs w hw]),sum_const,nsmul_eq_mul]
  have h : (8:ℝ) ≤ s.card := by exact_mod_cast hc
  linarith
end R3.Magic
