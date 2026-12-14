import R3.Shared

/-! The Fourier equations for the 10-copy certificate.
    No table of matrix entries or rank hypothesis occurs in the fixed-point theorem. -/
open Finset ComplexConjugate
noncomputable section
namespace R3.Magic.Certificate

/-- Output letters in the transformed coordinate. -/
abbrev Choices := Fin 10 → F

def fout (a : Word 10) (u : Choices) : Word 10 := fun i => ((a i).1, u i)

def fphase (a : Word 10) (u : Choices) : F := ∑ i, (a i).2 * u i

lemma phase_prod (p : Fin 10 → F) (s : Finset (Fin 10)) :
    (∏ i ∈ s, ZMod.stdAddChar (p i)) = ZMod.stdAddChar (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, AddChar.map_add_eq_mul]

theorem mon_pFourier (a : Word 10) (z : State) :
    (Real.sqrt 3 : ℂ)^10 * mon a (pFourier z) =
    ∑ u : Choices, ZMod.stdAddChar (fphase a u) * mon (fout a u) z := by
  have h (i : Fin 10) :
      (Real.sqrt 3 : ℂ) * pFourier z (a i) =
      ∑ j : F, ZMod.stdAddChar ((a i).2 * j) * z ((a i).1, j) := by
    unfold pFourier
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]
  have he : (Real.sqrt 3 : ℂ)^10 = ∏ _i : Fin 10, (Real.sqrt 3 : ℂ) := by simp
  rw [he, mon, ← prod_mul_distrib]
  simp_rw [h]
  rw [Fintype.prod_sum (κ := fun _ : Fin 10 => F)]
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib, phase_prod]
  rfl

lemma sqrt_scale : (Real.sqrt 3 : ℂ)^10 * (Real.sqrt 3 : ℂ)^10 = 59049 := by
  rw [← pow_add, show 10+10=2*10 by rfl, pow_mul, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

theorem bim_pFourier (a b : Word 10) (z : State) :
    59049 * bim a b (pFourier z) =
    ∑ u : Choices, ∑ v : Choices, ZMod.stdAddChar (fphase a u - fphase b v) *
      bim (fout a u) (fout b v) z := by
  have hh := congrArg conj (mon_pFourier b z)
  simp only [map_mul, map_pow, Complex.conj_ofReal, map_sum, char_conj] at hh
  have h := congrArg₂ (· * ·) (mon_pFourier a z) hh
  calc
    _ = _ := by
      rw [bim, ← sqrt_scale, mul_mul_mul_comm _ _ (mon a _)]
    _ = _ := h
    _ = _ := by
      dsimp only
      rw [sum_mul]
      simp only [mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul, bim]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring

def frelabel (t : Fin 4) (x : QP) : QP :=
  if t = 3 then (x.2,x.1) else (x.1 + (t.val : F) * x.2, x.2)

lemma frelabel_affine (t : Fin 4) : IsAffine (frelabel t) := by
  unfold IsAffine frelabel
  by_cases ht : t = 3
  · simp only [ht, if_true]
    exact ⟨(Equiv.prodComm F F).bijective, by intros; simp⟩
  · simp only [ht, if_false]
    constructor
    · constructor
      · rintro ⟨a,b⟩ ⟨c,d⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h,rfl⟩ := h
        simp_all
      · rintro ⟨a,b⟩
        exact ⟨(a - (t.val : F) * b, b), by simp⟩
    · intro x y
      ext <;> simp
      ring

variable {z : State} (e : Ensemble z)

lemma Ensemble.avg_sum {α : Type} [Fintype α] (G : α → State → ℂ) :
    e.avg (fun v => ∑ i, G i v) = ∑ i, e.avg (G i) := by
  simp only [Ensemble.avg, mul_sum]
  exact sum_comm

lemma Ensemble.avg_mul (c : ℂ) (G : State → ℂ) :
    e.avg (fun v => c * G v) = c * e.avg G := by
  simp only [Ensemble.avg, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem Ensemble.moment_fourier_expansion (a b : Word 10) :
    59049 * e.moment a b =
    ∑ u : Choices, ∑ v : Choices, ZMod.stdAddChar (fphase a u - fphase b v) *
      e.moment (fout a u) (fout b v) := by
  rw [← e.moment_fourier a b, ← e.avg_mul]
  simp only [bim_pFourier, e.avg_sum, e.avg_mul, Ensemble.moment]

def fweight (a b : Word 10) (u v : Choices) : ℤ :=
  (if fphase a u = fphase b v then 3 else 0) - 1

lemma fweight_re (a b : Word 10) (u v : Choices) (r : ℝ) :
    2 * (ZMod.stdAddChar (fphase a u - fphase b v) * (r : ℂ)).re =
    (fweight a b u v : ℝ) * r := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← mul_assoc, real_char]
  simp only [sub_eq_zero]
  unfold fweight
  push_cast
  split <;> norm_num

variable {ι : Type*} [DecidableEq ι]

def frow (orbit : Word 10 → Word 10 → Option ι) (a b : Word 10) (j : ι) : ℤ :=
  ∑ u : Choices, ∑ v : Choices,
    if orbit (fout a u) (fout b v) = some j then fweight a b u v else 0

def fourierMatrix (orbit : Word 10 → Word 10 → Option ι)
    (left right : ι → Word 10) (i j : ι) : ℤ :=
  ∑ t : Fin 4, frow orbit (frelabel t ∘ left i) (frelabel t ∘ right i) j

variable [Fintype ι] {orbit : Word 10 → Word 10 → Option ι} {y : ι → ℝ}

lemma frow_eval (a b : Word 10) :
    ∑ j, (frow orbit a b j : ℝ) * y j =
    ∑ u : Choices, ∑ v : Choices,
      (fweight a b u v : ℝ) * (orbit (fout a u) (fout b v)).elim 0 y := by
  simp only [frow, Int.cast_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  cases orbit (fout a u) (fout b v) <;> simp [ite_mul]

theorem frow_moment
    (mom : ∀ a b, e.moment a b = (((orbit a b).elim 0 y : ℝ) : ℂ))
    (a b : Word 10) :
    ∑ j, (frow orbit a b j : ℝ) * y j = 2 * 59049 * (e.moment a b).re := by
  rw [frow_eval]
  have h := congrArg Complex.re (e.moment_fourier_expansion a b)
  have h' := congrArg ((2:ℝ) * ·) h
  simp only [mom, Complex.re_sum, mul_sum, fweight_re] at h'
  rw [mom]
  rw [← h']
  simp [Complex.mul_re, mul_assoc]

theorem fourierFixed {left right : ι → Word 10}
    (mom : ∀ a b, e.moment a b = (((orbit a b).elim 0 y : ℝ) : ℂ))
    (rep : ∀ i, orbit (left i) (right i) = some i) :
    ∀ i, (∑ j, (fourierMatrix orbit left right i j : ℝ) * y j) = (8 * 59049 : ℝ) * y i := by
  intro i
  simp only [fourierMatrix, Int.cast_sum, sum_mul]
  rw [sum_comm]
  simp_rw [frow_moment e mom]
  have ht (t : Fin 4) : e.moment (frelabel t ∘ left i) (frelabel t ∘ right i) =
      ((y i : ℝ) : ℂ) := by
    rw [e.moment_affine _ (frelabel_affine t), mom, rep]
    rfl
  simp only [ht, Complex.ofReal_re, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

end R3.Magic.Certificate

#print axioms R3.Magic.Certificate.fourierFixed

namespace R3.Magic.Certificate

def multiplicity {n : ℕ} (a : Word n) (x : QP) : ℕ :=
  (Finset.univ.filter fun i => a i = x).card

lemma mon_counts {n : ℕ} (a : Word n) (u : State) :
    mon a u = ∏ x, u x ^ multiplicity a x := by
  unfold mon
  rw [← Finset.prod_fiberwise Finset.univ a]
  apply prod_congr rfl
  intro x _
  exact prod_eq_pow_card (fun i hi => congrArg u (mem_filter.mp hi).2)

end R3.Magic.Certificate
