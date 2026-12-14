import R3.Magic

noncomputable section
open Finset ComplexConjugate
namespace R3.Magic
variable {p : ℕ} [Fact p.Prime]

def cubic (u : ZMod p) (x : Point p) := x.1^3 + 3*u*x.1*x.2^2
def coeff (u : ZMod p) (a h : Point p) : Point p :=
  (6*(a.1*h.1+u*a.2*h.2), 6*u*(a.1*h.2+a.2*h.1))
def diff (u : ZMod p) (a b x : Point p) :=
  cubic u (x+a) - cubic u x + dot x b
lemma mixed (u : ZMod p) (a b h x : Point p) :
    diff u a b (x+h) - diff u a b x =
      dot (coeff u a h) x + (diff u a b h - diff u a b 0) := by
  simp only [diff,cubic,dot,coeff,Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  ring

lemma coeff_ne (h6 : (6 : ZMod p) ≠ 0) {u : ZMod p} (hu : ¬IsSquare u)
    {a h : Point p} (ha : a ≠ 0) (hh : h ≠ 0) : coeff u a h ≠ 0 := by
  have hu0 : u ≠ 0 := fun he => hu ⟨0, by rw [he, mul_zero]⟩
  have hd : a.1^2-u*a.2^2 ≠ 0 := by
    intro ht
    by_cases hz : a.2 = 0
    · rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at ht
      exact ha (Prod.ext (by by_contra h; exact (pow_ne_zero 2 h) ht) hz)
    · apply hu
      refine ⟨a.1/a.2, ?_⟩
      field_simp
      linear_combination -ht
  intro he
  have h1 : a.1*h.1+u*a.2*h.2 = 0 :=
    (mul_eq_zero.mp (show 6*(a.1*h.1+u*a.2*h.2) = 0 from congrArg Prod.fst he)).resolve_left h6
  have h2 : a.1*h.2+a.2*h.1 = 0 :=
    (mul_eq_zero.mp (show 6*u*(a.1*h.2+a.2*h.1) = 0 from congrArg Prod.snd he)).resolve_left
      (mul_ne_zero h6 hu0)
  apply hh
  apply Prod.ext
  · change h.1 = 0
    apply (mul_eq_zero.mp (show (a.1^2-u*a.2^2)*h.1 = 0 by
      linear_combination a.1*h1-u*a.2*h2)).resolve_left hd
  · change h.2 = 0
    apply (mul_eq_zero.mp (show (a.1^2-u*a.2^2)*h.2 = 0 by
      linear_combination a.1*h2-a.2*h1)).resolve_left hd

lemma square_transform (f : Point p → ZMod p) :
    (↑(‖∑ x, ZMod.stdAddChar (f x)‖^2 : ℝ) : ℂ) =
      ∑ h, ∑ x, ZMod.stdAddChar (f (x+h) - f x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, mul_sum, sum_comm]
  apply sum_congr rfl
  intro x _
  rw [char_conj, sum_mul]
  symm
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => by
    simp [sub_eq_add_neg, AddChar.map_add_eq_mul])

lemma diff_norm (h6 : (6 : ZMod p) ≠ 0) {u : ZMod p} (hu : ¬IsSquare u)
    {a : Point p} (ha : a ≠ 0) (b : Point p) :
    ‖∑ x, ZMod.stdAddChar (diff u a b x)‖^2 = (p:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [square_transform, sum_eq_single (0 : Point p)]
  · simp [Fintype.card_prod, ZMod.card, sq]
  · intro h _ hh
    simp_rw [mixed, AddChar.map_add_eq_mul, ← sum_mul]
    change (∑ x, phase (coeff u a h) x) * _ = 0
    rw [orth, if_neg (coeff_ne h6 hu ha hh), zero_mul]
  · simp

def alltop (u : ZMod p) (x : Point p) := ZMod.stdAddChar (cubic u x) / (p:ℂ)
lemma norm_alltop (u : ZMod p) : energy (alltop u) = 1 := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp [energy, alltop, ZMod.stdAddChar_apply, Fintype.card_prod, ZMod.card]
  field_simp

lemma amp_alltop (u : ZMod p) (a b : Point p) :
    amp (alltop u) a b = (∑ x, ZMod.stdAddChar (diff u a b x)) / (p:ℂ)^2 := by
  rw [amp, sum_div]
  apply sum_congr rfl
  intro x _
  simp only [alltop, phase, diff, map_div₀, map_natCast, char_conj,
    sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

lemma zero_shift (u : ZMod p) (b : Point p) (hb : b ≠ 0) :
    amp (alltop u) 0 b = 0 := by
  rw [amp_alltop]
  simp only [diff, add_zero, sub_self, zero_add]
  have hh (x : Point p) : ZMod.stdAddChar (dot x b) = phase b x := by
    simp [phase, dot, mul_comm]
  simp_rw [hh]
  rw [orth, if_neg hb, zero_div]

lemma profile (h6 : (6 : ZMod p) ≠ 0) {u : ZMod p} (hu : ¬IsSquare u)
    {a : Point p} (ha : a ≠ 0) (b : Point p) :
    spectrum (alltop u) (a,b) = 1 / (p:ℝ)^2 := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  change ‖amp _ a b‖^2 = _
  rw [amp_alltop, norm_div, div_pow, diff_norm h6 hu ha, norm_pow, Complex.norm_natCast]
  field_simp

lemma count_equal (f : Point p → ℂ) (hf : energy f = 1)
    (hz : ∀ b : Point p, b ≠ 0 → amp f 0 b = 0)
    (hh : ∀ a : Point p, a ≠ 0 → ∀ b, spectrum f (a,b) = 1/(p:ℝ)^2) :
    purity f = target p := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hs (w : Point p × Point p) : (spectrum f w)^2 =
      spectrum f w / (p:ℝ)^2 + (if w = 0 then 1-1/(p:ℝ)^2 else 0) := by
    rcases w with ⟨a,b⟩
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        change (spectrum f 0)^2 = spectrum f 0 / _ + (if (0 : Point p × Point p) = 0 then _ else _)
        rw [spectrum_zero f hf, if_pos rfl]
        ring
      · simp [Prod.ext_iff, hb, spectrum, hz b hb]
    · simp [Prod.ext_iff, ha, hh a ha b]; ring
  unfold purity target
  simp_rw [hs, sum_add_distrib, ← sum_div, weyl_mass f hf]
  simp only [sum_ite_eq', mem_univ, if_true]
  field_simp
  ring

theorem attainment (hp : 5 ≤ p) :
    ∃ f : Point p → ℂ, energy f = 1 ∧ purity f = target p := by
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    have hp' : p.Prime := Fact.out
    have h2 : (2 : ZMod p) ≠ 0 := by
      have h : (2:ℕ) < p := by omega
      exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 from fun e => by
        apply_fun ZMod.val at e; rw [ZMod.val_natCast, Nat.mod_eq_of_lt h, ZMod.val_zero] at e; omega)
    have h3 : (3 : ZMod p) ≠ 0 := by
      have h : (3:ℕ) < p := by omega
      exact_mod_cast (show ((3:ℕ) : ZMod p) ≠ 0 from fun e => by
        apply_fun ZMod.val at e; rw [ZMod.val_natCast, Nat.mod_eq_of_lt h, ZMod.val_zero] at e; omega)
    rw [show (6:ZMod p) = 2*3 by ring]
    exact mul_ne_zero h2 h3
  exact ⟨alltop u, norm_alltop u, count_equal _ (norm_alltop u) (zero_shift u)
    (fun _ ha => profile h6 hu ha)⟩
#print axioms count_equal
#print axioms attainment
end R3.Magic
