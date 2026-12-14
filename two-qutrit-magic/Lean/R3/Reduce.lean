import R3.Objective
import R3.Sym
open Finset ComplexConjugate
namespace R3.Magic.Certificate
open Sparse
variable {l d k : ℕ} {z : State}

structure Squares (d k : ℕ) where
  lhs : Fin d → Word 5
  rhs : Fin d → Word 5
  coeff : Fin k → Fin d → ℤ

namespace Squares
variable (s : Squares d k) (r : Routes l)

def cross (a b : Fin d) :=
  r.tag (multiplicity (s.lhs a) + multiplicity (s.rhs b))
        (multiplicity (s.rhs a) + multiplicity (s.lhs b))

def columns (j : Fin k) (i : Fin l) : ℤ :=
  Compute.total fun a => Compute.total fun b =>
    if s.cross r a b = some i then s.coeff j a * s.coeff j b else 0

theorem columns_eq (j : Fin k) (i : Fin l) :
    s.columns r j i = column (s.cross r) (s.coeff j) (some i) := by
  simp only [columns,Compute.total_eq,column]

theorem nonneg (e : Ensemble z) (h : r.Legal) (j : Fin k) :
    0 ≤ ∑ i, (s.columns r j i : ℝ) * r.values e i := by
  let G (t : e.Ω) (a : Fin d) := bim (s.lhs a) (s.rhs a) (e.U t)
  let y (o : Option (Fin l)) : ℝ := o.elim 0 (r.values e)
  have hm (a b : Fin d) :
      y (s.cross r a b) = ∑ t, e.μ t * (G t a * conj (G t b)).re := by
    have hh := r.eval e h (Fin.append (s.lhs a) (s.rhs b)) (Fin.append (s.rhs a) (s.lhs b))
    rw [append_mult,append_mult] at hh
    refine hh.trans (sum_congr rfl ?_)
    intro t _
    congr 2
    simp only [G,bim,append_mon,map_mul,starRingEnd_apply,star_star]
    ring
  have hn := column_nonneg (φ := Int.castRingHom ℝ) e.prob hm (s.coeff j)
  rw [pair,Fintype.sum_option] at hn
  simpa only [columns_eq,y,Option.elim, mul_zero, zero_add,Int.coe_castRingHom] using hn
end Squares

namespace Routes
variable (r : Routes l)

/-- Each bad pair contributes the product of two strictly positive word counts. -/
def violations : ℤ := degreeSum 10 fun a => degreeSum 10 fun b =>
  if r.legal a b then 0 else 1

theorem violations_iff : r.violations = 0 ↔ r.Legal := by
  let v (a b : Word 10) : ℤ :=
    if r.legal (multiplicity a) (multiplicity b) then 0 else 1
  have hv (a b : Word 10) : 0 ≤ v a b := by unfold v; split <;> norm_num
  simp only [violations,degreeSum_eq]
  change (∑ a, ∑ b, v a b) = 0 ↔ _
  rw [sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (fun b _ => hv a b))]
  simp only [mem_univ,forall_true_left,Legal]
  apply forall_congr'
  intro a
  rw [sum_eq_zero_iff_of_nonneg (fun b _ => hv a b)]
  simp [v]

def check (s : Squares d k) (q : ℤ) (w : Fin k → ℤ) : Bool :=
  r.validRep && (r.violations == 0) &&
  Compute.accept r.fourier r.objCoeff r.normCoeff (s.columns r) q w

theorem of_check (s : Squares d k) (q : ℤ) (w : Fin k → ℤ)
    (ok : r.check s q w = true) : QutritClaim := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Compute.accept_iff, violations_iff] at ok
  obtain ⟨⟨hr,h⟩,⟨hq,hw⟩,hc⟩ := ok
  intro z hz
  obtain ⟨e⟩ := ensemble_exists z hz
  exact integer_bound hq hw hc (r.fixed e h hr) (r.norm_eval e h) (r.obj_eval e h) (s.nonneg r e h)

theorem minimum_of_check (s : Squares d k) (q : ℤ) (w : Fin k → ℤ)
    (ok : r.check s q w = true) :
    IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ purity z = x} (17/81) := by
  refine ⟨attain3, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact r.of_check s q w ok z hz

end Routes
end R3.Magic.Certificate
