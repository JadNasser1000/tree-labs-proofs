import R3.Small

/-!
Finite inference for the two-qutrit certificate. The exact computation is
expressed over a coefficient ring. Only the moment evaluations use real numbers.
In particular the check uses two transpose multiplications and no division.
-/

noncomputable section
open Finset ComplexConjugate
namespace R3.Magic.Certificate

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [CommRing K]

/-- A vector of coefficients evaluated against a real moment vector. -/
def pair (φ : K →+* ℝ) (u : ι → K) (y : ι → ℝ) : ℝ :=
  ∑ i, φ (u i) * y i

def trans (A : ι → ι → K) (u : ι → K) (j : ι) : K :=
  ∑ i, A i j * u i

/-- The row equations for the averaged moments, with denominators cleared. -/
def Fixed (φ : K →+* ℝ) (A : ι → ι → K) (D : K) (y : ι → ℝ) : Prop :=
  ∀ i, pair φ (A i) y = φ D * y i

/-- C k is stored as the k-th coefficient vector, as in the checker. -/
def residual (H I : ι → K) (C : κ → ι → K) (q : K) (w : κ → K) (i : ι) : K :=
  q * (81 * H i - 17 * I i) - ∑ k, C k i * w k

def projected (A : ι → ι → K) (D : K) (u : ι → K) (i : ι) : K :=
  18 * trans A (trans A u) i + (3 * D) * trans A u i - (D * D) * u i

lemma trans_pair {φ : K →+* ℝ} {A : ι → ι → K} {D : K} {y : ι → ℝ}
    (fix : Fixed φ A D y) (u : ι → K) :
    pair φ (trans A u) y = φ D * pair φ u y := by
  unfold pair trans
  simp only [map_sum, map_mul, sum_mul]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = φ (u i) * pair φ (A i) y := by
      rw [pair, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [fix i]; ring

lemma projected_pair {φ : K →+* ℝ} {A : ι → ι → K} {D : K} {y : ι → ℝ}
    (fix : Fixed φ A D y) (u : ι → K) :
    pair φ (projected A D u) y = 20 * (φ D)^2 * pair φ u y := by
  have hu := trans_pair fix u
  have hv := trans_pair fix (trans A u)
  unfold pair at hu hv ⊢
  simp only [projected, map_sub, map_add, map_mul, map_ofNat, sub_mul, add_mul,
    mul_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [hv, hu]
  ring

lemma projection_inference {φ : K →+* ℝ} {A : ι → ι → K} {D : K} {y : ι → ℝ}
    (fix : Fixed φ A D y) (hD : φ D ≠ 0) {u : ι → K}
    (check : ∀ i, projected A D u i = 0) : pair φ u y = 0 := by
  have hz : pair φ (projected A D u) y = 0 := by simp [pair, check]
  rw [projected_pair fix] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

lemma residual_pair (φ : K →+* ℝ) (H I : ι → K) (C : κ → ι → K) (q : K)
    (w : κ → K) (y : ι → ℝ) :
    pair φ (residual H I C q w) y =
      φ q * (81 * pair φ H y - 17 * pair φ I y) - ∑ k, φ (w k) * pair φ (C k) y := by
  unfold pair residual
  simp only [map_sub, map_mul, map_ofNat, map_sum, sub_mul, sum_mul, sum_sub_distrib,
    mul_assoc, ← mul_sum]
  rw [sum_comm (f := fun i k => φ (C k i) * (φ (w k) * y i))]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- The exact weighted identity also identifies which squares vanish at equality. -/
theorem weighted_identity {φ : K →+* ℝ} {A : ι → ι → K} {D : K}
    {H I : ι → K} {C : κ → ι → K} {q : K} {w : κ → K} {y : ι → ℝ} {f : ℝ}
    (hD : φ D ≠ 0)
    (check : ∀ i, projected A D (residual H I C q w) i = 0)
    (fix : Fixed φ A D y) (unit : pair φ I y = 1) (obj : pair φ H y = f) :
    φ q * (81 * f - 17) = ∑ k, φ (w k) * pair φ (C k) y := by
  have hr := projection_inference fix hD check
  rw [residual_pair, unit, obj, mul_one] at hr
  exact sub_eq_zero.mp hr

theorem infer_bound {φ : K →+* ℝ} {A : ι → ι → K} {D : K}
    {H I : ι → K} {C : κ → ι → K} {q : K} {w : κ → K} {y : ι → ℝ} {f : ℝ}
    (hD : φ D ≠ 0) (hq : 0 < φ q) (hw : ∀ k, 0 ≤ φ (w k))
    (check : ∀ i, projected A D (residual H I C q w) i = 0)
    (fix : Fixed φ A D y) (unit : pair φ I y = 1) (obj : pair φ H y = f)
    (squares : ∀ k, 0 ≤ pair φ (C k) y) : 17 / 81 ≤ f := by
  have eqn := weighted_identity hD check fix unit obj
  have h : 0 ≤ φ q * (81 * f - 17) :=
    eqn.symm ▸ (show 0 ≤ ∑ k, φ (w k) * pair φ (C k) y from
      sum_nonneg fun k _ => mul_nonneg (hw k) (squares k))
  have := nonneg_of_mul_nonneg_right h hq
  linarith


theorem rational_bound {A : ι → ι → ℚ} {D : ℚ}
    {H I : ι → ℚ} {C : κ → ι → ℚ} {q : ℚ} {w : κ → ℚ} {y : ι → ℝ} {f : ℝ}
    (hD : D ≠ 0) (hq : 0 < q) (hw : ∀ k, 0 < w k)
    (check : ∀ i, projected A D (residual H I C q w) i = 0)
    (fix : ∀ i, (∑ j, (A i j : ℝ) * y j) = (D : ℝ) * y i)
    (unit : (∑ i, (I i : ℝ) * y i) = 1) (obj : (∑ i, (H i : ℝ) * y i) = f)
    (squares : ∀ k, 0 ≤ ∑ i, (C k i : ℝ) * y i) : 17 / 81 ≤ f := by
  refine infer_bound (φ := Rat.castHom ℝ) (y := y) ?_ ?_ ?_ check fix unit obj squares
  · exact (show (D : ℝ) ≠ 0 by exact_mod_cast hD)
  · exact (show (0 : ℝ) < q by exact_mod_cast hq)
  · intro k
    exact (show (0 : ℝ) ≤ w k by exact_mod_cast (hw k).le)

theorem integer_bound {A : ι → ι → ℤ}
    {H I : ι → ℤ} {C : κ → ι → ℤ} {q : ℤ} {w : κ → ℤ} {y : ι → ℝ} {f : ℝ}
    (hq : 0 < q) (hw : ∀ k, 0 < w k)
    (check : ∀ i, projected A (8 * 59049) (residual H I C q w) i = 0)
    (fix : ∀ i, (∑ j, (A i j : ℝ) * y j) = (8 * 59049 : ℝ) * y i)
    (unit : (∑ i, (I i : ℝ) * y i) = 1) (obj : (∑ i, (H i : ℝ) * y i) = f)
    (squares : ∀ k, 0 ≤ ∑ i, (C k i : ℝ) * y i) : 17 / 81 ≤ f := by
  refine infer_bound (φ := Int.castRingHom ℝ) (y := y) ?_ ?_ ?_ check ?_ unit obj squares
  · norm_num
  · exact (show (0 : ℝ) < q by exact_mod_cast hq)
  · intro k
    exact (show (0 : ℝ) ≤ w k by exact_mod_cast (hw k).le)
  · intro i
    rw [map_mul, map_ofNat, map_ofNat]
    exact fix i

section Squares

variable {ν Ω : Type*} [Fintype ν] [Fintype Ω] [DecidableEq ι]

/-- Collect the coefficients of a square by the orbit of each ordered pair. -/
def column (orbit : ν → ν → ι) (z : ν → K) (i : ι) : K :=
  ∑ a, ∑ b, if orbit a b = i then z a * z b else 0

lemma column_pair (φ : K →+* ℝ) (orbit : ν → ν → ι) (z : ν → K) (y : ι → ℝ) :
    pair φ (column orbit z) y = ∑ a, ∑ b, φ (z a) * φ (z b) * y (orbit a b) := by
  unfold pair column
  simp only [map_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [apply_ite φ, ite_mul]

lemma complex_square (v : ν → ℝ) (g : ν → ℂ) :
    (∑ a, ∑ b, v a * v b * (g a * conj (g b)).re) = ‖∑ a, (v a : ℂ) * g a‖^2 := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  simp only [map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A common finite ensemble of monomial values suffices for the square
    inequalities. The weights need not sum to one for this implication. -/
theorem column_identity {φ : K →+* ℝ} {orbit : ν → ν → ι} {y : ι → ℝ}
    {μ : Ω → ℝ} {g : Ω → ν → ℂ}
    (mom : ∀ a b, y (orbit a b) = ∑ s, μ s * (g s a * conj (g s b)).re)
    (z : ν → K) :
    pair φ (column orbit z) y = ∑ s, μ s * ‖∑ a, (φ (z a) : ℂ) * g s a‖^2 := by
  rw [column_pair]
  simp_rw [mom, mul_sum, ← complex_square (fun a => φ (z a))]
  simp_rw [mul_sum]
  rw [sum_comm (f := fun s a => ∑ b, μ s * (φ (z a) * φ (z b) *
    (g s a * conj (g s b)).re))]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro b _
  ring


theorem column_nonneg {φ : K →+* ℝ} {orbit : ν → ν → ι} {y : ι → ℝ}
    {μ : Ω → ℝ} {g : Ω → ν → ℂ} (prob : ∀ s, 0 ≤ μ s)
    (mom : ∀ a b, y (orbit a b) = ∑ s, μ s * (g s a * conj (g s b)).re)
    (z : ν → K) : 0 ≤ pair φ (column orbit z) y := by
  rw [column_identity mom]
  exact sum_nonneg fun s _ => mul_nonneg (prob s) (sq_nonneg _)

/-- The diagonal is counted once and each strict lower entry twice. -/
def triangular [LinearOrder ν] (orbit : ν → ν → ι) (z : ν → K) (i : ι) : K :=
  ∑ a, ∑ b, if b < a then (if orbit a b = i then 2 * z a * z b else 0)
    else if a = b then (if orbit a b = i then z a * z b else 0) else 0

omit [Fintype ι] in
lemma triangular_eq [LinearOrder ν] (orbit : ν → ν → ι)
    (sym : ∀ a b, orbit a b = orbit b a) (z : ν → K) :
    triangular orbit z = column orbit z := by
  funext i
  let t := fun a b => if orbit a b = i then z a * z b else 0
  let lower := fun a b => if b < a then t a b else 0
  let weak := fun a b => if b ≤ a then t a b else 0
  have swap : (∑ a, ∑ b, lower a b) = ∑ a, ∑ b, lower b a := sum_comm
  calc
    triangular orbit z i = ∑ a, ∑ b, (weak a b + lower a b) := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rcases lt_trichotomy b a with h|h|h
      · by_cases e : orbit a b = i <;> simp [t, weak, lower, e, h, h.le]
        ring
      · subst b; simp [weak, lower, t]
      · simp [weak, lower, h.not_ge, h.not_gt, h.ne]
    _ = ∑ a, ∑ b, (weak a b + lower b a) := by simp only [sum_add_distrib, swap]
    _ = column orbit z i := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rcases le_or_gt b a with h|h
      · simp [weak, lower, t, h, h.not_gt]
      · simp [weak, lower, t, h.not_ge, h, sym b a, mul_comm (z b)]

/-- End-to-end conditional result in the integer format of the checker.
    The computational premises are separated from the state-dependent ones. -/
theorem certificate [LinearOrder ν] {orbit : ν → ν → ι} {A : ι → ι → ℤ}
    {H I : ι → ℤ} {q : ℤ} {w : κ → ℤ} {z : κ → ν → ℤ}
    (sym : ∀ a b, orbit a b = orbit b a)
    (hq : 0 < q) (hw : ∀ k, 0 < w k)
    (check : ∀ i, projected A (8 * 59049)
      (residual H I (fun k => triangular orbit (z k)) q w) i = 0)
    {f : Point 3 → ℂ} {y : ι → ℝ} {μ : Ω → ℝ} {g : Ω → ν → ℂ}
    (fix : ∀ i, (∑ j, (A i j : ℝ) * y j) = (8 * 59049 : ℝ) * y i)
    (unit : (∑ i, (I i : ℝ) * y i) = 1)
    (obj : (∑ i, (H i : ℝ) * y i) = purity f)
    (prob : ∀ s, 0 ≤ μ s)
    (mom : ∀ a b, y (orbit a b) = ∑ s, μ s * (g s a * conj (g s b)).re) :
    17 / 81 ≤ purity f := by
  refine integer_bound hq hw check fix unit obj ?_
  intro k
  rw [triangular_eq orbit sym]
  exact column_nonneg (φ := Int.castRingHom ℝ) prob mom (z k)

end Squares

section Weyl
variable {p : ℕ} [NeZero p]

/-- In the convention X|t⟩ = |t+1⟩, apply Z^b X^a in each factor. -/
def productWeyl (a b : Point p) (f : Point p → ℂ) (x : Point p) : ℂ :=
  ZMod.stdAddChar (b.1*x.1) * ZMod.stdAddChar (b.2*x.2) *
    f (x.1-a.1, x.2-a.2)

theorem product_amp (f : Point p → ℂ) (a b : Point p) :
    (∑ x, conj (f x) * productWeyl a b f x) = amp f (-a) b := by
  unfold amp productWeyl phase dot
  apply sum_congr rfl
  intro x _
  rw [AddChar.map_add_eq_mul, mul_comm x.1 b.1, mul_comm x.2 b.2]
  change _ = conj (f x) * f (x.1 + -a.1, x.2 + -a.2) * _
  simp only [sub_eq_add_neg]
  ring

theorem product_purity (f : Point p → ℂ) :
    (∑ a, ∑ b, ‖∑ x, conj (f x) * productWeyl a b f x‖^4) / (p:ℝ)^2 = purity f := by
  conv_rhs => rw [purity, Fintype.sum_prod_type]
  simp only [spectrum, product_amp, ← pow_mul]
  exact congrArg (· / (p:ℝ)^2)
    (Equiv.sum_comp (Equiv.neg (Point p)) (fun a => ∑ b, ‖amp f a b‖^4))

end Weyl

#print axioms certificate
#print axioms rational_bound
#print axioms integer_bound
#print axioms column_nonneg
#print axioms product_purity

section Coefficients

lemma real_char (t : ZMod 3) : 2 * (ZMod.stdAddChar t).re =
    (if t = 0 then 3 else 0) - 1 := by
  have h := AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar 3)
  have list (f : ZMod 3 → ℂ) : ∑ j, f j = f 0 + f 1 + f (-1) := by
    exact Fin.sum_univ_three f
  rw [list, zero_mul, one_mul, neg_one_mul, AddChar.map_zero_eq_one, ZMod.card] at h
  apply Complex.ofReal_injective
  rw [← Complex.add_conj, char_conj]
  split_ifs at h ⊢ <;> push_cast at h ⊢ <;> linear_combination h

def coeff (c : ZMod 3 → ℤ) := ∑ j, (c j : ℂ) * ZMod.stdAddChar j

/-- Twice the real Fourier product, with the integer arithmetic used in each row. -/
theorem fourier_entry (c d : ZMod 3 → ℤ) :
    2 * (coeff c * conj (coeff d)).re =
    ((∑ j, (3 * c j - ∑ i, c i) * d j : ℤ) : ℝ) := by
  have term (i j : ZMod 3) :
      2 * ((c i : ℂ) * ZMod.stdAddChar i * conj ((d j : ℂ) * ZMod.stdAddChar j)).re =
        (if i = j then 3 * (c i : ℝ) else 0) * d j - c i * (d j : ℝ) := by
    have h : (c i : ℂ) * ZMod.stdAddChar i * conj ((d j : ℂ) * ZMod.stdAddChar j) =
        ((c i : ℝ) : ℂ) * ((d j : ℝ) : ℂ) * ZMod.stdAddChar (i + -j) := by
      simp only [map_mul, char_conj, map_intCast, Complex.ofReal_intCast, AddChar.map_add_eq_mul]
      ring
    rw [h, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_left_comm, real_char,
      ← sub_eq_add_neg]
    simp only [sub_eq_zero]
    split <;> ring
  unfold coeff
  rw [map_sum, mul_sum]
  simp only [sum_mul, Complex.re_sum, mul_sum, term]
  push_cast
  apply sum_congr rfl
  intro j _
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul]
  simp [sub_mul]

#print axioms fourier_entry
end Coefficients
end R3.Magic.Certificate
