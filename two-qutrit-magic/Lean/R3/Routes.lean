import R3.SymMask
import R3.FourierCount
import R3.Sound

open Finset ComplexConjugate
namespace R3.Magic.Certificate
open Sparse

variable {z : State} {n l : ℕ}

lemma Ensemble.same_counts (e : Ensemble z) {a b c d : Word n}
    (h : multiplicity a = multiplicity c) (k : multiplicity b = multiplicity d) :
    e.moment a b = e.moment c d := by
  simp only [moment, avg, bim, mon_counts,h,k]

def affineTest (g : QP → QP) : Bool :=
  decide ((∀ x y, g x = g y → x = y) ∧ ∀ x y, g (x+y) = g x + g y - g 0)

lemma affineTest_ok {g : QP → QP} (h : affineTest g = true) : IsAffine g := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  have hi : Function.Injective g := fun {x y} => h₁ x y
  exact ⟨(Fintype.bijective_iff_injective_and_card g).2 ⟨hi,rfl⟩, h₂⟩

/-- A table can use arbitrary indices. Each retained entry gives an affine
    witness, with optional transposition, from the indicated representative. -/
structure Routes (l : ℕ) where
  left : Fin l → Word 10
  right : Fin l → Word 10
  tag : Counts → Counts → Option (Fin l)
  move : Counts → Counts → QP → QP

namespace Routes
variable (r : Routes l)

def legal (m n : Counts) : Bool :=
  match r.tag m n with
  | none => decide (sig m ≠ sig n)
  | some i =>
    let g := r.move m n
    let a := multiplicity (g ∘ r.left i)
    let b := multiplicity (g ∘ r.right i)
    affineTest g && decide ((m = a ∧ n = b) ∨ (m = b ∧ n = a))

def validRep : Bool :=
  Compute.allFin fun i =>
    decide (r.tag (multiplicity (r.left i)) (multiplicity (r.right i)) = some i)

def Legal : Prop :=
  ∀ a b : Word 10, r.legal (multiplicity a) (multiplicity b) = true

noncomputable def values (e : Ensemble z) (i : Fin l) :=
  (e.moment (r.left i) (r.right i)).re

theorem realize (e : Ensemble z) (h : r.Legal) (a b : Word 10) :
    e.moment a b =
      (((r.tag (multiplicity a) (multiplicity b)).elim 0 (r.values e) : ℝ) : ℂ) := by
  have hv := h a b
  unfold legal at hv
  cases he : r.tag (multiplicity a) (multiplicity b) with
  | none =>
    rw [he] at hv
    rw [e.moment_vanish a b (of_decide_eq_true hv)]
    simp
  | some i =>
    rw [he] at hv
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
    let g := r.move (multiplicity a) (multiplicity b)
    change _ = ((e.moment (r.left i) (r.right i)).re : ℂ)
    rw [e.moment_real, ← e.moment_affine g (affineTest_ok hv.1) (r.left i) (r.right i)]
    rcases hv.2 with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact e.same_counts ha hb
    · exact (e.same_counts ha hb).trans (e.moment_swap _ _)

def fourier := Sparse.matrix r.tag r.left r.right

theorem fixed (e : Ensemble z) (h : r.Legal) (hr : r.validRep = true) :
    ∀ i, (∑ j, (r.fourier i j : ℝ) * r.values e j) = (8 * 59049 : ℝ) * r.values e i := by
  refine Sparse.fixed e (r.realize e h) ?_
  intro i
  exact of_decide_eq_true ((Compute.allFin_iff _).mp hr i)

theorem eval (e : Ensemble z) (h : r.Legal) (a b : Word 10) :
    (r.tag (multiplicity a) (multiplicity b)).elim 0 (r.values e) =
    ∑ s, e.μ s * (bim a b (e.U s)).re := by
  have t := congrArg Complex.re (r.realize e h a b)
  simpa only [Ensemble.moment, Ensemble.avg, Complex.re_sum,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero] using t.symm
end Routes
end R3.Magic.Certificate
