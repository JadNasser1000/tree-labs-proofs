import R3.Alltop
noncomputable section
open Finset ComplexConjugate
namespace R3.Magic
variable {p : ℕ} [Fact p.Prime]
def liftPhase (x : ZMod p) : ZMod (p*p) := ↑x.val * (p : ZMod (p*p))
lemma liftChar (x : ZMod p) : ZMod.stdAddChar (liftPhase x) = ZMod.stdAddChar x := by
  have he : liftPhase x = ((↑x.val * (p:ℤ) : ℤ) : ZMod (p*p)) := by
    simp [liftPhase]
  rw [he, ZMod.stdAddChar_coe]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp

def phaseState (F : Point p → ZMod (p*p)) (x : Point p) :=
  ZMod.stdAddChar (F x) / (p:ℂ)
def suitable (F : Point p → ZMod (p*p)) (c : Point p → Point p → Point p) : Prop :=
  ∀ a h, a ≠ 0 → h ≠ 0 → c a h ≠ 0 ∧ ∀ x,
    F (x+h+a) - F (x+h) - (F (x+a) - F x) =
      liftPhase (dot (c a h) x) + (F (h+a) - F h - (F a - F 0))

def f2 (x : Point 2) : ZMod (2*2) := x.1.val*x.2.val
def c2 (a h : Point 2) : Point 2 :=
  (a.2*h.2 + a.1*h.2 + a.2*h.1, a.1*h.1+a.1*h.2+a.2*h.1)
def f3 (x : Point 3) : ZMod (3*3) := (x.1.val:ZMod 9)^3 - 3*x.1.val*(x.2.val:ZMod 9)^2
def c3 (a h : Point 3) : Point 3 :=
  (2*(a.1*h.1-a.2*h.2), a.1*h.2+a.2*h.1)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
theorem ok2 : suitable f2 c2 := by unfold suitable; decide +kernel
theorem ok3 : suitable f3 c3 := by unfold suitable; decide +kernel

lemma general_square (g : Point p → ℂ) :
    (↑(‖∑ x, g x‖^2 : ℝ) : ℂ) = ∑ h, ∑ x, g (x+h) * conj (g x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, mul_sum, sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_mul]
  symm
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => by simp)

lemma smallAttain {F : Point p → ZMod (p*p)} {c : Point p → Point p → Point p}
    (hs : suitable F c) :
    ∃ f : Point p → ℂ, energy f = 1 ∧ purity f = target p := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hen : energy (phaseState F) = 1 := by
    simp [energy, phaseState, ZMod.stdAddChar_apply, Fintype.card_prod, ZMod.card]
    field_simp
  let g := fun (a b x : Point p) => ZMod.stdAddChar (F (x+a) - F x) * phase b x
  have ham (a b : Point p) : amp (phaseState F) a b = (∑ x, g a b x) / (p:ℂ)^2 := by
    rw [amp, sum_div]
    apply sum_congr rfl
    intro x _
    have hx : phase b x = phase x b := by simp [phase, dot, mul_comm]
    simp only [g, phaseState, map_div₀, map_natCast, char_conj, hx, sub_eq_add_neg,
      AddChar.map_add_eq_mul]
    ring
  refine ⟨phaseState F, hen, count_equal _ hen ?_ ?_⟩
  · intro b hb
    rw [ham]
    simp only [g, add_zero, sub_self, AddChar.map_zero_eq_one, one_mul, orth, if_neg hb, zero_div]
  · intro a ha b
    have H (h x : Point p) : g a b (x+h) * conj (g a b x) =
        ZMod.stdAddChar (F (x+h+a) - F (x+h) - (F (x+a) - F x)) * phase b h := by
      have he : phase b (x+h) * conj (phase b x) = phase b h := by
        have hx (y : Point p) : phase b y = phase y b := by simp [phase, dot, mul_comm]
        rw [hx (x+h), hx x, phase_diff, add_sub_cancel_left, hx]
      unfold g
      rw [map_mul, char_conj, mul_mul_mul_comm, he, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    have hnorm : ‖∑ x, g a b x‖^2 = (p:ℝ)^2 := by
      apply Complex.ofReal_injective
      rw [general_square, sum_eq_single (0 : Point p)]
      · simp_rw [H]
        simp [phase, dot, Fintype.card_prod, ZMod.card, sq]
      · intro h _ hh
        obtain ⟨hc, he⟩ := hs a h ha hh
        simp_rw [H, he, AddChar.map_add_eq_mul, liftChar, ← sum_mul]
        change (∑ x, phase (c a h) x) * _ * _ = _
        rw [orth, if_neg hc, zero_mul, zero_mul]
      · simp
    change ‖amp _ a b‖^2 = _
    rw [ham, norm_div, div_pow, hnorm, norm_pow, Complex.norm_natCast]
    field_simp

theorem all_prime_attainment : ∃ f : Point p → ℂ, energy f = 1 ∧ purity f = target p := by
  by_cases h : 5 ≤ p
  · exact attainment h
  have h0 : p.Prime := Fact.out
  have h1 := h0.two_le
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) h0
  rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
  · exact smallAttain ok2
  · exact smallAttain ok3

theorem remaining_iff : Eq59 ↔ ∀ (p : ℕ) [Fact p.Prime] (f : Point p → ℂ), energy f = 1 →
    ((p:ℝ)^2-1)/((p:ℝ)^2*((p:ℝ)^2+1)) ≤ spread f := by
  constructor
  · intro H p _ f hf
    exact (exact_gap f hf).mp ((H p).2 (show purity f ∈ {r | ∃ g : Point p → ℂ,
      energy g = 1 ∧ purity g = r} from ⟨f,hf,rfl⟩))
  · intro H p _
    refine ⟨all_prime_attainment, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact (exact_gap f hf).mpr (H p f hf)

#print axioms ok2
#print axioms ok3
#print axioms all_prime_attainment
#print axioms remaining_iff
end R3.Magic
