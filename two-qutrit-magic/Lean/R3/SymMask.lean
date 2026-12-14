import R3.Sym
import R3.Fourier

noncomputable section
open Finset ComplexConjugate
namespace R3.Magic.Certificate

/-- Five coordinates of the character mask, ordered from low to high ternary digit. -/
def mask (i : Fin 5) (x : QP) : F :=
  if i = 0 then x.1 else if i = 1 then x.2 else if i = 2 then x.1^2
  else if i = 3 then x.2^2 else x.1*x.2

def sig (m : QP → ℕ) (i : Fin 5) : F := ∑ x, m x • mask i x

lemma mask_quadratic (i : Fin 5) : Quadratic (mask i) := by
  intro a
  have e : ∀ t : Fin 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
  rcases e i with rfl|rfl|rfl|rfl|rfl
  · refine ⟨0, fun x => ?_⟩
    simp [mask,dot]
  · refine ⟨0, fun x => ?_⟩
    simp [mask,dot]
  · refine ⟨(2*a.1,0), fun x => ?_⟩
    simp +decide [mask,dot]
    ring
  · refine ⟨(0,2*a.2), fun x => ?_⟩
    simp +decide [mask,dot]
    ring
  · refine ⟨(a.2,a.1), fun x => ?_⟩
    simp +decide [mask,dot]
    ring

private lemma char_sum_QP (g : QP → F) (s : Finset QP) :
    ZMod.stdAddChar (∑ x ∈ s, g x) = ∏ x ∈ s, ZMod.stdAddChar (g x) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert x s hx ih =>
    rw [sum_insert hx, prod_insert hx, AddChar.map_add_eq_mul, ih]

lemma mon_mask {n : ℕ} (a : Word n) (i : Fin 5) (u : State) :
    mon a (chirp (mask i) u) = ZMod.stdAddChar (sig (multiplicity a) i) * mon a u := by
  simp only [mon_counts, chirp, mul_pow, prod_mul_distrib, sig, char_sum_QP, AddChar.map_nsmul_eq_pow]

lemma bim_mask {n : ℕ} (a b : Word n) (i : Fin 5) (u : State) :
    bim a b (chirp (mask i) u) =
    ZMod.stdAddChar (sig (multiplicity a) i - sig (multiplicity b) i) * bim a b u := by
  rw [bim, bim, mon_mask, mon_mask, map_mul, char_conj, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

namespace Ensemble
variable {z : State} (e : Ensemble z) {n : ℕ}

theorem moment_vanish (a b : Word n) (h : sig (multiplicity a) ≠ sig (multiplicity b)) :
    e.moment a b = 0 := by
  by_contra hne
  apply h
  funext i
  let v := sig (multiplicity a) i - sig (multiplicity b) i
  have he : ZMod.stdAddChar v * e.moment a b = 1 * e.moment a b := by
    rw [one_mul, moment, ← avg_mul]
    unfold v
    simp_rw [← bim_mask]
    exact e.quadratic _ (mask_quadratic i) _ (bim_balanced a b)
  have ht : ZMod.stdAddChar v = ZMod.stdAddChar (0 : F) := by
    rw [AddChar.map_zero_eq_one]
    exact mul_right_cancel₀ hne he
  exact sub_eq_zero.mp (ZMod.injective_stdAddChar ht)

theorem moment_swap (a b : Word n) : e.moment a b = e.moment b a := by
  symm
  have h (u : State) : bim b a u = bim a b (conjugate u) := by
    simp [bim,mon,conjugate,map_prod,mul_comm]
  exact (show e.moment b a = e.avg (fun u => bim a b (conjugate u)) by
    simp_rw [moment, avg, h]).trans (e.conjugation _ (bim_balanced a b))

theorem moment_real (a b : Word n) : ((e.moment a b).re : ℂ) = e.moment a b := by
  apply Complex.conj_eq_iff_re.mp
  calc
    _ = e.moment b a := by
      simp only [moment, avg, map_sum, map_mul, Complex.conj_ofReal, bim]
      apply sum_congr rfl
      intro s _
      simp [mul_comm]
    _ = _ := e.moment_swap b a

end Ensemble
end R3.Magic.Certificate
