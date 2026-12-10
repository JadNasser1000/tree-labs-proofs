module

public import Ray111.Data
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

/-!
# Linear algebra of the five-party ray

Vectors are functions `z : ℕ → ℝ` on masks `0, …, 31`.  This file is generated from the
row list of `lean-legacy/Extremality.lean`; every row is a subadditivity or
monogamy-of-mutual-information instance that is tight on `ray`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Ray111

set_option maxHeartbeats 4000000

/-- The 30 subadditivity / MMI instances used for extremality (as inequalities). -/
def Ineq30 (z : ℕ → ℝ) : Prop :=
  (z 15 ≤ z 16 + z 31) ∧
  (z 23 ≤ z 8 + z 31) ∧
  (z 24 ≤ z 8 + z 16) ∧
  (z 27 ≤ z 4 + z 31) ∧
  (z 20 ≤ z 4 + z 16) ∧
  (z 12 ≤ z 4 + z 8) ∧
  (z 29 ≤ z 2 + z 31) ∧
  (z 18 ≤ z 2 + z 16) ∧
  (z 10 ≤ z 2 + z 8) ∧
  (z 6 ≤ z 2 + z 4) ∧
  (z 30 ≤ z 1 + z 31) ∧
  (z 17 ≤ z 1 + z 16) ∧
  (z 9 ≤ z 1 + z 8) ∧
  (z 5 ≤ z 1 + z 4) ∧
  (z 3 ≤ z 1 + z 2) ∧
  (z 1 + z 2 + z 16 + z 19 ≤ z 3 + z 17 + z 18) ∧
  (z 1 + z 4 + z 8 + z 13 ≤ z 5 + z 9 + z 12) ∧
  (z 1 + z 4 + z 16 + z 21 ≤ z 5 + z 17 + z 20) ∧
  (z 1 + z 8 + z 16 + z 25 ≤ z 9 + z 17 + z 24) ∧
  (z 1 + z 8 + z 22 + z 31 ≤ z 9 + z 23 + z 30) ∧
  (z 1 + z 10 + z 16 + z 27 ≤ z 11 + z 17 + z 26) ∧
  (z 1 + z 14 + z 16 + z 31 ≤ z 15 + z 17 + z 30) ∧
  (z 2 + z 4 + z 8 + z 14 ≤ z 6 + z 10 + z 12) ∧
  (z 2 + z 4 + z 16 + z 22 ≤ z 6 + z 18 + z 20) ∧
  (z 2 + z 4 + z 24 + z 30 ≤ z 6 + z 26 + z 28) ∧
  (z 2 + z 4 + z 25 + z 31 ≤ z 6 + z 27 + z 29) ∧
  (z 2 + z 5 + z 24 + z 31 ≤ z 7 + z 26 + z 29) ∧
  (z 2 + z 8 + z 21 + z 31 ≤ z 10 + z 23 + z 29) ∧
  (z 3 + z 4 + z 8 + z 15 ≤ z 7 + z 11 + z 12) ∧
  (z 4 + z 8 + z 19 + z 31 ≤ z 12 + z 23 + z 27)

/-- The same 30 rows as equalities. -/
def Eq30 (z : ℕ → ℝ) : Prop :=
  (z 15 = z 16 + z 31) ∧
  (z 23 = z 8 + z 31) ∧
  (z 24 = z 8 + z 16) ∧
  (z 27 = z 4 + z 31) ∧
  (z 20 = z 4 + z 16) ∧
  (z 12 = z 4 + z 8) ∧
  (z 29 = z 2 + z 31) ∧
  (z 18 = z 2 + z 16) ∧
  (z 10 = z 2 + z 8) ∧
  (z 6 = z 2 + z 4) ∧
  (z 30 = z 1 + z 31) ∧
  (z 17 = z 1 + z 16) ∧
  (z 9 = z 1 + z 8) ∧
  (z 5 = z 1 + z 4) ∧
  (z 3 = z 1 + z 2) ∧
  (z 1 + z 2 + z 16 + z 19 = z 3 + z 17 + z 18) ∧
  (z 1 + z 4 + z 8 + z 13 = z 5 + z 9 + z 12) ∧
  (z 1 + z 4 + z 16 + z 21 = z 5 + z 17 + z 20) ∧
  (z 1 + z 8 + z 16 + z 25 = z 9 + z 17 + z 24) ∧
  (z 1 + z 8 + z 22 + z 31 = z 9 + z 23 + z 30) ∧
  (z 1 + z 10 + z 16 + z 27 = z 11 + z 17 + z 26) ∧
  (z 1 + z 14 + z 16 + z 31 = z 15 + z 17 + z 30) ∧
  (z 2 + z 4 + z 8 + z 14 = z 6 + z 10 + z 12) ∧
  (z 2 + z 4 + z 16 + z 22 = z 6 + z 18 + z 20) ∧
  (z 2 + z 4 + z 24 + z 30 = z 6 + z 26 + z 28) ∧
  (z 2 + z 4 + z 25 + z 31 = z 6 + z 27 + z 29) ∧
  (z 2 + z 5 + z 24 + z 31 = z 7 + z 26 + z 29) ∧
  (z 2 + z 8 + z 21 + z 31 = z 10 + z 23 + z 29) ∧
  (z 3 + z 4 + z 8 + z 15 = z 7 + z 11 + z 12) ∧
  (z 4 + z 8 + z 19 + z 31 = z 12 + z 23 + z 27)

/-- Rank 30 in dimension 31: a vector with `z 0 = 0` satisfying the 30 tight rows is a multiple
of the ray. -/
theorem ray_of_eq30 (z : ℕ → ℝ) (h0 : z 0 = 0) (h : Eq30 z) : ∀ m < 32, z m = z 31 * ray m := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩ := h
  intro m hm
  interval_cases m <;> simp only [ray, rayN] <;> norm_num <;> linarith

/-- If two vectors satisfying the 30 inequalities add up to a multiple of the ray, both satisfy
the 30 rows with equality. -/
theorem eq30_of_sum (z₁ z₂ : ℕ → ℝ) (k : ℝ) (h₁ : Ineq30 z₁) (h₂ : Ineq30 z₂)
    (hsum : ∀ m < 32, z₁ m + z₂ m = k * ray m) : Eq30 z₁ ∧ Eq30 z₂ := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29⟩ := h₁
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29⟩ := h₂
  have s1 := hsum 1 (by norm_num)
  have s2 := hsum 2 (by norm_num)
  have s3 := hsum 3 (by norm_num)
  have s4 := hsum 4 (by norm_num)
  have s5 := hsum 5 (by norm_num)
  have s6 := hsum 6 (by norm_num)
  have s7 := hsum 7 (by norm_num)
  have s8 := hsum 8 (by norm_num)
  have s9 := hsum 9 (by norm_num)
  have s10 := hsum 10 (by norm_num)
  have s11 := hsum 11 (by norm_num)
  have s12 := hsum 12 (by norm_num)
  have s13 := hsum 13 (by norm_num)
  have s14 := hsum 14 (by norm_num)
  have s15 := hsum 15 (by norm_num)
  have s16 := hsum 16 (by norm_num)
  have s17 := hsum 17 (by norm_num)
  have s18 := hsum 18 (by norm_num)
  have s19 := hsum 19 (by norm_num)
  have s20 := hsum 20 (by norm_num)
  have s21 := hsum 21 (by norm_num)
  have s22 := hsum 22 (by norm_num)
  have s23 := hsum 23 (by norm_num)
  have s24 := hsum 24 (by norm_num)
  have s25 := hsum 25 (by norm_num)
  have s26 := hsum 26 (by norm_num)
  have s27 := hsum 27 (by norm_num)
  have s28 := hsum 28 (by norm_num)
  have s29 := hsum 29 (by norm_num)
  have s30 := hsum 30 (by norm_num)
  have s31 := hsum 31 (by norm_num)
  simp only [ray, rayN] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31
  norm_num at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith

/-- **Pinning rigidity** (algebraic core).  A vector dominating `k • ray`, equal to it on the
heavy singletons, pairs and exceptional triples, and satisfying six subadditivity bounds and the
five rows of the table (cyclic, two MMI, two purified subadditivity), equals `k • ray`. -/
theorem pinRigidity (z : ℕ → ℝ) (k : ℝ)
    (dom : ∀ m < 32, k * ray m ≤ z m)
    (fixed : ∀ m < 32, rayN m ≤ rayN (31 - m) → z m = k * ray m)
    (t13 : z 13 ≤ z 1 + z 12) (t14 : z 14 ≤ z 2 + z 12) (t19 : z 19 ≤ z 1 + z 18)
    (t21 : z 21 ≤ z 1 + z 20) (t22 : z 22 ≤ z 2 + z 20) (t25 : z 25 ≤ z 1 + z 24)
    (cyc : z 3 + z 4 + z 10 + z 15 + z 24 + z 30 ≤ z 7 + z 11 + z 14 + z 26 + z 28)
    (mmi1 : z 1 + z 10 + z 16 + z 27 ≤ z 11 + z 17 + z 26)
    (mmi2 : z 1 + z 14 + z 16 + z 31 ≤ z 15 + z 17 + z 30)
    (sa1 : z 23 ≤ z 8 + z 31) (sa2 : z 29 ≤ z 2 + z 31) :
    ∀ m < 32, z m = k * ray m := by
  have c0 := fixed 0 (by norm_num) (by decide)
  have c1 := fixed 1 (by norm_num) (by decide)
  have c2 := fixed 2 (by norm_num) (by decide)
  have c3 := fixed 3 (by norm_num) (by decide)
  have c4 := fixed 4 (by norm_num) (by decide)
  have c5 := fixed 5 (by norm_num) (by decide)
  have c6 := fixed 6 (by norm_num) (by decide)
  have c7 := fixed 7 (by norm_num) (by decide)
  have c8 := fixed 8 (by norm_num) (by decide)
  have c9 := fixed 9 (by norm_num) (by decide)
  have c10 := fixed 10 (by norm_num) (by decide)
  have c11 := fixed 11 (by norm_num) (by decide)
  have c12 := fixed 12 (by norm_num) (by decide)
  have c16 := fixed 16 (by norm_num) (by decide)
  have c17 := fixed 17 (by norm_num) (by decide)
  have c18 := fixed 18 (by norm_num) (by decide)
  have c20 := fixed 20 (by norm_num) (by decide)
  have c24 := fixed 24 (by norm_num) (by decide)
  have c26 := fixed 26 (by norm_num) (by decide)
  have c28 := fixed 28 (by norm_num) (by decide)
  have d13 := dom 13 (by norm_num)
  have d14 := dom 14 (by norm_num)
  have d15 := dom 15 (by norm_num)
  have d19 := dom 19 (by norm_num)
  have d21 := dom 21 (by norm_num)
  have d22 := dom 22 (by norm_num)
  have d23 := dom 23 (by norm_num)
  have d25 := dom 25 (by norm_num)
  have d27 := dom 27 (by norm_num)
  have d29 := dom 29 (by norm_num)
  have d30 := dom 30 (by norm_num)
  have d31 := dom 31 (by norm_num)
  simp only [ray, rayN] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c16 c17 c18 c20 c24 c26 c28 d13 d14 d15 d19 d21 d22 d23 d25 d27 d29 d30 d31
  norm_num at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c16 c17 c18 c20 c24 c26 c28 d13 d14 d15 d19 d21 d22 d23 d25 d27 d29 d30 d31
  intro m hm
  interval_cases m <;> simp only [ray, rayN] <;> norm_num <;> linarith

end Ray111
