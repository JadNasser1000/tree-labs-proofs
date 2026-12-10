module
public import Converse.KleinData
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
namespace Spriet.Converse.Klein
open scoped BigOperators ComplexConjugate ComplexOrder
open Matrix
/-- Every normalized KD-positive complex vector gives mass 1/4 on a rectangle
of area four. This proof uses the two Fourier marginal identities. -/
theorem pure_score {A : Mat} (hA : A ∈ Pure) : score A ≤ 9 := by
  classical
  obtain ⟨v, hu, rfl, hp⟩ := hA
  let x := fun i => ‖v i‖
  let y := fun k => ‖fourier v k‖
  let Q := fun i k => (kd (proj v) i k).re
  have e (i k) : 2 * Q i k = x i * y k := abs_entry v hp i k
  have er (i) : 2 * x i ^ 2 = x i * ∑ k, y k := by
    rw [← rows v i,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => e i k)
  have ec (k) : 2 * y k ^ 2 = (∑ i, x i) * y k := by
    rw [← cols v k,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => e i k)
  have et : (∑ i, x i) * (∑ k, y k) = 2 := by
    rw [Finset.sum_mul]
    simp_rw [← er, ← Finset.mul_sum]
    change 2 * (∑ i, ‖v i‖ ^ 2) = 2
    rw [hu,mul_one]
  let S := Finset.univ.filter fun i => x i ≠ 0
  let T := Finset.univ.filter fun k => y k ≠ 0
  have eqQ (i k) : Q i k = if i ∈ S then if k ∈ T then 1/4 else 0 else 0 := by
    by_cases hi : x i = 0
    · simpa [S,hi] using (show Q i k = 0 by have := e i k; rw [hi,zero_mul] at this; linarith)
    by_cases hk : y k = 0
    · simpa [S,T,hi,hk] using (show Q i k = 0 by have := e i k; rw [hk,mul_zero] at this; linarith)
    simp [S,T,hi,hk]
    have a : 2*x i = ∑ k, y k := mul_left_cancel₀ hi (by linarith only [er i] : x i * (2*x i) = x i * ∑ k, y k)
    have b : 2*y k = ∑ i, x i := mul_right_cancel₀ hk (by linarith only [ec k] : (2*y k) * y k = (∑ i, x i) * y k)
    rw [← a, ← b] at et
    nlinarith [e i k]
  have total : ∑ i, ∑ k, Q i k = 1 := by
    change ∑ i, ∑ k, (kd (proj v) i k).re = 1
    simp_rw [rows]
    exact hu
  simp_rw [eqQ] at total
  have count : (S.card : ℝ) * (T.card : ℝ) = 4 := by
    simpa [Finset.sum_ite_mem, Finset.sum_ite_irrel, mul_assoc] using
      (show (∑ i : I, ∑ k : I, (if i ∈ S then if k ∈ T then (1:ℝ)/4 else 0 else 0)) * 4 = 4 by rw [total]; norm_num)
  have hst : S.card * T.card = 4 := by exact_mod_cast count
  have hb : (∑ i ∈ S, ∑ k ∈ T, (D i k : ℝ)) ≤ 36 := by exact_mod_cast rectangles S T hst
  change ∑ i, ∑ k, (D i k : ℝ) * Q i k ≤ 9
  simp_rw [eqQ]
  simpa [mul_ite,Finset.sum_ite_mem,Finset.sum_ite_irrel, ← Finset.sum_mul] using
    (show (∑ i ∈ S, ∑ k ∈ T, (D i k : ℝ)) * (1/4) ≤ 9 by linarith)

noncomputable def scoreLinear : Mat →ₗ[ℝ] ℝ where
  toFun := score
  map_add' X Y := by
    simp [score,kd,Matrix.add_apply,add_mul,mul_add,add_div,Finset.sum_add_distrib]
  map_smul' c X := by
    have eqn (i k : I) : kd (c • X) i k = (c : ℂ) * kd X i k := by
      simp [kd, Matrix.smul_apply, Complex.real_smul, Fin.sum_univ_four]
      ring
    simp only [score,eqn,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- A separating density for the four-dimensional Fourier pair. -/
theorem klein_four_separation :
    rho.PosSemidef ∧ rho.trace = 1 ∧ KDPositive rho ∧
      rho ∉ closure (convexHull ℝ Pure) := by
  refine ⟨rho_psd,rho_trace,rho_kd,?_⟩
  let F := scoreLinear
  have cont : Continuous score := by
    unfold score kd
    fun_prop
  let half : Set Mat := {A | F A ≤ 9}
  have closed : IsClosed half := isClosed_le cont continuous_const
  have convex : Convex ℝ half := by
    intro A hA B hB a b ha hb hab
    change F (a • A + b • B) ≤ 9
    change F A ≤ 9 at hA
    change F B ≤ 9 at hB
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hA ha,mul_le_mul_of_nonneg_left hB hb]
  intro h
  have hrs : score rho ≤ 9 :=
    closure_minimal (convexHull_min (fun _ hp => pure_score hp) convex) closed h
  rw [rho_score] at hrs
  norm_num at hrs

end Spriet.Converse.Klein
