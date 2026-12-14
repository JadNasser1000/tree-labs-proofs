import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
open Finset ComplexConjugate
namespace R3.Magic
abbrev Point (p : ℕ) := ZMod p × ZMod p
variable {p : ℕ} [NeZero p]
def dot (x b : Point p) : ZMod p := x.1*b.1 + x.2*b.2
def phase (x b : Point p) := ZMod.stdAddChar (dot x b)
def energy (f : Point p → ℂ) : ℝ := ∑ x, ‖f x‖^2
-- Modulation by b after pulling the input back along x ↦ x+a.
def amp (f : Point p → ℂ) (a b : Point p) : ℂ :=
  ∑ x, (conj (f x) * f (x+a)) * phase x b
def spectrum (f : Point p → ℂ) (w : Point p × Point p) : ℝ := ‖amp f w.1 w.2‖^2
def purity (f : Point p → ℂ) := (∑ w, (spectrum f w)^2) / (p:ℝ)^2
def target (p : ℕ) := (2*(p:ℝ)^2-1) / (p:ℝ)^4
def Eq59 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], IsLeast {r : ℝ | ∃ f : Point p → ℂ, energy f = 1 ∧ purity f = r}
    (target p)

lemma char_conj (x : ZMod p) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]
lemma orth (x : Point p) :
    ∑ b, phase x b = if x = 0 then (p:ℂ)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [phase, dot, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul]
  simp_rw [mul_comm x.1, mul_comm x.2, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  by_cases h : x.1 = 0 <;> by_cases k : x.2 = 0 <;>
    simp [Prod.ext_iff, h, k, ZMod.card, sq]
lemma phase_diff (x y b : Point p) :
    phase x b * conj (phase y b) = phase (x-y) b := by
  unfold phase
  rw [char_conj, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

lemma parseval (g : Point p → ℂ) :
    ∑ b, ‖∑ x, g x * phase x b‖^2 = (p:ℝ)^2 * energy g := by
  apply Complex.ofReal_injective
  simp only [energy, Complex.ofReal_mul, Complex.ofReal_sum, Complex.sq_norm,
    ← Complex.mul_conj, Complex.ofReal_pow, Complex.ofReal_natCast, map_sum, map_mul,
    sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have h (x y : Point p) :
      (∑ b, g x * phase x b * (conj (g y) * conj (phase y b))) =
      g x * conj (g y) * (if (x-y) = 0 then (p:ℂ)^2 else 0) := by
    rw [← orth, mul_sum]
    apply sum_congr rfl
    intro b _
    rw [← phase_diff]
    ring
  simp_rw [h, sub_eq_zero]
  simp [mul_comm]

theorem weyl_mass (f : Point p → ℂ) (hf : energy f = 1) :
    ∑ w, spectrum f w = (p:ℝ)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [spectrum, amp]
  have hh (a : Point p) := parseval (fun x => conj (f x) * f (x+a))
  simp_rw [hh, ← mul_sum]
  simp only [energy, norm_mul, RCLike.norm_conj, mul_pow]
  rw [sum_comm]
  have he (x : Point p) : ∑ a, ‖f (x+a)‖^2 = 1 :=
    (Equiv.sum_comp (Equiv.addLeft x) (fun y => ‖f y‖^2)).trans hf
  simp_rw [← mul_sum, he, mul_one]
  exact (congrArg ((p:ℝ)^2 * ·) hf).trans (mul_one _)

lemma spectrum_zero (f : Point p → ℂ) (hf : energy f = 1) :
    spectrum f 0 = 1 := by
  have h : amp f 0 0 = 1 := by
    rw [← Complex.ofReal_one, ← hf]
    simp [amp, phase, dot, energy, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  change ‖amp f 0 0‖^2 = 1
  simp [h]

#print axioms Eq59
-- Exact identity for deviations from the best constant nonidentity spectrum.
def spread (f : Point p → ℂ) :=
  ∑ w ∈ univ.erase (0 : Point p × Point p), (spectrum f w - 1/((p:ℝ)^2+1))^2

theorem variance (f : Point p → ℂ) (hf : energy f = 1) :
    purity f = 2/((p:ℝ)^2+1) + spread f / (p:ℝ)^2 := by
  let S := univ.erase (0 : Point p × Point p)
  have eq (u : Point p × Point p → ℝ) : ∑ i ∈ S, u i = (∑ i, u i) - u 0 :=
    eq_sub_of_add_eq (sum_erase_add _ u (mem_univ _))
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hc : (0:ℝ) < (p:ℝ)^2+1 := by positivity
  unfold purity spread
  change _ = _ + (∑ w ∈ S, (spectrum f w - 1/((p:ℝ)^2+1))^2) / (p:ℝ)^2
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    eq, sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, ZMod.card, weyl_mass f hf,
    spectrum_zero f hf]
  push_cast
  field_simp
  ring

theorem sic_bound (f : Point p → ℂ) (hf : energy f = 1) :
    2/((p:ℝ)^2+1) ≤ purity f := by
  rw [variance f hf]
  exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem exact_gap (f : Point p → ℂ) (hf : energy f = 1) :
    target p ≤ purity f ↔ ((p:ℝ)^2-1)/((p:ℝ)^2*((p:ℝ)^2+1)) ≤ spread f := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hc : (0:ℝ) < (p:ℝ)^2+1 := by positivity
  rw [variance f hf]
  unfold target
  field_simp
  constructor <;> intro h <;> linarith

#print axioms variance
#print axioms sic_bound
#print axioms exact_gap
#print axioms weyl_mass
#print axioms spectrum_zero

theorem flat_bound (f : Point p → ℂ) (hf : energy f = 1)
    (hz : ∀ b : Point p, b ≠ 0 → amp f 0 b = 0) : target p ≤ purity f := by
  let D : ℝ := (p:ℝ)^2
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hd : 0 < D := by unfold D; positivity
  let r : Point p × Point p → ℝ := fun w =>
    if w.1 = 0 then (if w.2 = 0 then 1 else 0) else 1/D
  have z0 : spectrum f (0,0) = 1 := spectrum_zero f hf
  have hr (w : Point p × Point p) : (spectrum f w - r w)^2 =
      spectrum f w ^ 2 - 2 * spectrum f w / D +
        (if w.1 = 0 then (if w.2 = 0 then 2/D-1 else 0) else 1/D^2) := by
    rcases w with ⟨a,b⟩
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b; simp [r,z0]
      · simp [spectrum, r, hb, hz b hb]
    · simp [r,ha]; ring
  have ha : (∑ w : Point p × Point p,
      (if w.1 = 0 then (if w.2 = 0 then 2/D-1 else 0) else 1/D^2)) =
      1/D := by
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_irrel, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    rw [← sum_erase_add _ _ (mem_univ (0 : Point p))]
    rw [sum_congr (s₂ := univ.erase (0 : Point p)) rfl (g := fun _ => ((↑(p*p) : ℝ) * (1/D^2))) (fun i hi => if_neg (mem_erase.mp hi).1)]
    simp [card_erase_of_mem, Fintype.card_prod, ZMod.card, D]
    rw [Nat.cast_sub (by have := Nat.pos_of_ne_zero (NeZero.ne p); exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    field_simp
    ring
  have hs : 0 ≤ ∑ w, (spectrum f w - r w)^2 := sum_nonneg fun i _ => sq_nonneg _
  simp_rw [hr, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, weyl_mass f hf, ha] at hs
  unfold D at hs
  unfold target purity
  field_simp at hs ⊢
  linarith
#print axioms flat_bound
end R3.Magic
