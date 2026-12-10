import Arithmetic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace ModularTwelve
open Real Finset

noncomputable def spinCos (L k j : ℕ) := cos ((2*π*k/L)*j)

theorem residue_cos_zero {L k : ℕ} (hk : 0<k) (hL : k<L) :
    (∑ j ∈ range L,spinCos L k j)=0 := by
  have lp : 0<(L:ℝ) := by exact_mod_cast hk.trans hL
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have kl : (k:ℝ)<L := by exact_mod_cast hL
  let a := 2*π*k/L
  have az : 0<a/2 := by dsimp [a]; positivity
  have al : a/2<π := by
    dsimp [a]; rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ lp]
    nlinarith only [mul_lt_mul_of_pos_left kl Real.pi_pos]
  have h := Real.sin_mul_sum_cos L a 0
  simp only [add_zero,show (L:ℝ)*a/2=k*π by dsimp [a]; field_simp,Real.sin_nat_mul_pi,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sin_pos_of_pos_of_lt_pi az al).ne'

private theorem product_identity {L k m : ℕ} (h : k≤m) (j : ℕ) :
    2*(spinCos L k j*spinCos L m j)=spinCos L (m+k) j+spinCos L (m-k) j := by
  unfold spinCos
  rw [Nat.cast_add,Nat.cast_sub h]
  let a := (2*π*(k:ℝ)/L)*j
  let b := (2*π*(m:ℝ)/L)*j
  rw [show 2*π*((m:ℝ)+k)/L*j=b+a by dsimp [a,b]; ring,
    show 2*π*((m:ℝ)-k)/L*j=b-a by dsimp [a,b]; ring,cos_add,cos_sub]
  change 2*(cos a*cos b)=_
  ring

theorem residue_cos_orthogonal {L k m : ℕ} (hk : 0<k) (hm : 0<m)
    (hkL : 2*k≤L) (hmL : 2*m≤L) (hne : k≠m) :
    (∑ j ∈ range L,spinCos L k j*spinCos L m j)=0 := by
  wlog h : k≤m generalizing k m
  · simpa only [mul_comm] using this hm hk hmL hkL hne.symm (by omega)
  have z := Finset.sum_congr (s₁:=range L) rfl (fun j _ => product_identity (L:=L) h j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,residue_cos_zero (by omega) (by omega),
    residue_cos_zero (by omega) (by omega)] at z
  linarith

theorem residue_cos_norm {L k : ℕ} (hk : 0<k) (hl : 2*k≤L) :
    (∑ j ∈ range L,spinCos L k j*spinCos L k j) = if 2*k=L then (L:ℝ) else (L:ℝ)/2 := by
  have lp : (L:ℝ)≠0 := by exact_mod_cast (show L≠0 by omega)
  have z := Finset.sum_congr (s₁:=range L) rfl (fun j _ => product_identity (L:=L) (k:=k) (m:=k) le_rfl j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Nat.sub_self] at z
  have zero (j : ℕ) : spinCos L 0 j=1 := by simp [spinCos]
  simp only [zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at z
  split_ifs with eq
  · have H (j : ℕ) : spinCos L (k+k) j=1 := by
      have e : k+k=L := by omega
      rw [e,spinCos,show 2*π*(L:ℝ)/L*j=j*(2*π) by field_simp,Real.cos_nat_mul_two_pi]
    simp only [H,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at z
    linarith
  · rw [residue_cos_zero (by omega) (by omega)] at z
    linarith

noncomputable def spinPolynomial (L : ℕ) (S : Finset ℕ) (b : ℝ) (a : ℕ → ℝ) (j : ℕ) :=
  b+∑ k ∈ S,a k*spinCos L k j

/-- Integer-spin positivity on a whole period recovers the constant component and
bounds every reduced cosine coefficient, including the order-two character. -/
theorem integer_spin_domination {L : ℕ} (hL : 0<L) (S : Finset ℕ) (b : ℝ) (a : ℕ → ℝ)
    (hs : ∀ k∈S,0<k ∧ 2*k≤L) (hp : ∀ j<L,0≤spinPolynomial L S b a j) :
    0≤b ∧ ∀ k∈S,|a k|≤2*b := by
  classical
  let P := spinPolynomial L S b a
  have lpos : 0<(L:ℝ) := by exact_mod_cast hL
  have sumP : (∑ j ∈ range L,P j)=L*b := by
    dsimp only [P,spinPolynomial]
    rw [Finset.sum_add_distrib,Finset.sum_comm (s:=range L) (t:=S)]
    have zero (k : ℕ) (h : k∈S) : (∑ j ∈ range L,a k*spinCos L k j)=0 := by
      rw [←Finset.mul_sum,residue_cos_zero (hs k h).1 (by obtain ⟨_,h⟩:=hs k h; omega),mul_zero]
    rw [Finset.sum_eq_zero zero]; simp
  have bp : 0≤b := nonneg_of_mul_nonneg_right (sumP ▸ Finset.sum_nonneg (fun j hj => hp j (mem_range.mp hj))) lpos
  refine ⟨bp,?_⟩
  intro k hk
  let D := ∑ j ∈ range L,spinCos L k j*spinCos L k j
  have cross : (∑ j ∈ range L,P j*spinCos L k j)=a k*D := by
    simp only [P,spinPolynomial,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    rw [←Finset.mul_sum,residue_cos_zero (hs k hk).1 (by obtain ⟨_,h⟩:=hs k hk; omega),mul_zero,zero_add,
      Finset.sum_comm (s:=range L) (t:=S)]
    simp_rw [mul_assoc,←Finset.mul_sum]
    apply Finset.sum_eq_single_of_mem k hk
    intro m hm ne
    rw [residue_cos_orthogonal (hs m hm).1 (hs k hk).1 (hs m hm).2 (hs k hk).2 ne,mul_zero]
  have H := Finset.abs_sum_le_sum_abs (fun j => P j*spinCos L k j) (range L)
  rw [cross,abs_mul] at H
  have bound : (∑ j ∈ range L,|P j*spinCos L k j|) ≤ L*b := by
    rw [←sumP]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul,abs_of_nonneg (hp j (mem_range.mp hj))]
    exact mul_le_of_le_one_right (hp j (mem_range.mp hj)) (abs_cos_le_one _)
  have d : (L:ℝ)/2≤D := by
    dsimp [D]
    rw [residue_cos_norm (hs k hk).1 (hs k hk).2]
    split_ifs <;> linarith
  have HH := (mul_le_mul_of_nonneg_left (d.trans (le_abs_self D)) (abs_nonneg (a k))).trans (H.trans bound)
  exact le_of_mul_le_mul_right (a:=(L:ℝ)) (by linarith only [HH, mul_comm (L:ℝ) b]) lpos

end ModularTwelve
