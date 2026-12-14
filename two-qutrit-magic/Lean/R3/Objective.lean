import R3.Routes
import R3.SymDegree

open Finset ComplexConjugate
namespace R3.Magic.Certificate
open Sparse
variable {l n m : ℕ} {z : State}

def quartetWord (q : Tuple4) : Word 4 :=
  fun i => if i.val = 0 then q.1 else if i.val = 1 then q.2.1 else if i.val = 2 then q.2.2.1 else q.2.2.2

lemma quartet_mon (q : Tuple4) (u : State) : mon (quartetWord q) u = prod4 u q := by
  rw [mon,Fin.prod_univ_four]
  rfl

lemma append_mult (a : Word m) (b : Word n) :
    multiplicity (Fin.append a b) = multiplicity a + multiplicity b := by
  funext x
  have w {k : ℕ} (c : Word k) :
      multiplicity c x = ∑ i, if c i = x then (1 : ℕ) else 0 := by
    simp [multiplicity]
  simp only [Pi.add_apply, w]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

lemma append_mon (a : Word m) (b : Word n) (u : State) :
    mon (Fin.append a b) u = mon a u * mon b u := by
  rw [mon,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,mon]

lemma diag_bim (a : Word n) (u : State) : bim a a u = (mass u a : ℂ) := by
  simp only [bim,mon,mass,map_prod,← prod_mul_distrib, Complex.mul_conj,
    Complex.ofReal_prod,Complex.sq_norm]

def lhsWord (t : Tuple4 × Word 6) : Word 10 := Fin.append (quartetWord t.1) t.2
def rhsWord (t : Tuple4 × Word 6) : Word 10 := Fin.append (quartetWord (shifted4 t.1)) t.2

lemma part_bim (t : Tuple4 × Word 6) (u : State) :
    (bim (lhsWord t) (rhsWord t) u).re = part u t := by
  have h : bim (lhsWord t) (rhsWord t) u =
      prod4 u t.1 * conj (prod4 u (shifted4 t.1)) * (mass u t.2 : ℂ) := by
    rw [← diag_bim]
    simp only [bim,lhsWord,rhsWord,append_mon,quartet_mon,map_mul]
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,sub_zero]
  rfl

lemma drop_hist {α : Type} [Fintype α] (idx : α → Option (Fin l)) (y : Fin l → ℝ)
    (e : Ensemble z) (V : e.Ω → α → ℝ)
    (h : ∀ a, (idx a).elim 0 y = ∑ s, e.μ s * V s a) :
    (∑ i, (hist idx (some i) : ℝ) * y i) = ∑ s, e.μ s * ∑ a, V s a := by
  have hh := hist_eval idx (fun t => t.elim 0 y) e.μ V h
  rw [Fintype.sum_option] at hh
  simpa using hh

namespace Routes
variable (r : Routes l)

def normCoeff (i : Fin l) : ℤ :=
  degreeSum 10 (fun t => if r.tag t t = some i then 1 else 0)
def objCoeff (i : Fin l) : ℤ :=
  ∑ q : Tuple4, degreeSum 6 (fun t =>
    if r.tag (multiplicity (quartetWord q) + t)
      (multiplicity (quartetWord (shifted4 q)) + t) = some i then 1 else 0)

theorem norm_eval (e : Ensemble z) (h : r.Legal) :
    (∑ i, (r.normCoeff i : ℝ) * r.values e i) = 1 := by
  let idx := fun a : Word 10 => r.tag (multiplicity a) (multiplicity a)
  have hi (a : Word 10) : (idx a).elim 0 (r.values e) = ∑ s, e.μ s * mass (e.U s) a := by
    simpa only [idx,diag_bim, Complex.ofReal_re] using r.eval e h a a
  have hnorm (i : Fin l) : r.normCoeff i = hist idx (some i) := degreeSum_eq _ _
  simp_rw [hnorm]
  rw [drop_hist _ _ e _ hi]
  simp only [mass_total,e.unit,one_pow,mul_one,e.tot]

theorem obj_eval (e : Ensemble z) (h : r.Legal) :
    (∑ i, (r.objCoeff i : ℝ) * r.values e i) = purity z := by
  let idx := fun t => r.tag (multiplicity (lhsWord t)) (multiplicity (rhsWord t))
  have hi (t) : (idx t).elim 0 (r.values e) = ∑ s, e.μ s * part (e.U s) t := by
    simpa only [idx,part_bim] using r.eval e h (lhsWord t) (rhsWord t)
  have hobj (i : Fin l) : r.objCoeff i = hist idx (some i) := by
    unfold hist
    rw [Fintype.sum_prod_type]
    simp only [objCoeff,degreeSum_eq,idx,lhsWord,rhsWord,append_mult]
  simp_rw [hobj]
  rw [drop_hist _ _ e _ hi]
  simp only [part_total,e.unit,e.inv,one_pow,mul_one,← sum_mul,e.tot,one_mul]
end Routes
end R3.Magic.Certificate
