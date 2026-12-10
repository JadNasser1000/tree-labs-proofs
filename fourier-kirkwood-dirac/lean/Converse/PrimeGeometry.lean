module
public import Converse.PrimeReduction
public import Mathlib.Algebra.Field.ZMod
@[expose] public section

namespace Spriet.Converse
open scoped Classical
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- If H contains independent coordinate elements, membership splits on the axes. -/
private theorem axis_form (H : AddSubgroup (ZMod p × ZMod q))
    (split : ∀ x y, (x,y) ∈ H → (x,0) ∈ H ∧ (0,y) ∈ H) :
    ∃ u v : Prop, ∀ x y, (x,y) ∈ H ↔ (u ∨ x=0) ∧ (v ∨ y=0) := by
  refine ⟨(1,0) ∈ H,(0,1) ∈ H,?_⟩
  intro x y
  have left (x : ZMod p) (t : ZMod p) (h : (x,0) ∈ H) : (t*x,0) ∈ H := by
    simpa [nsmul_eq_mul] using H.nsmul_mem h t.val
  have right (y : ZMod q) (t : ZMod q) (h : (0,y) ∈ H) : (0,t*y) ∈ H := by
    simpa [nsmul_eq_mul] using H.nsmul_mem h t.val
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := split x y h
    constructor
    · by_cases z : x=0
      · exact Or.inr z
      · exact Or.inl (by simpa [z] using left x x⁻¹ hl)
    · by_cases z : y=0
      · exact Or.inr z
      · exact Or.inl (by simpa [z] using right y y⁻¹ hr)
  · rintro ⟨hl,hr⟩
    have hl' : (x,0) ∈ H := by
      rcases hl with hl|rfl
      · simpa using left 1 x hl
      · exact H.zero_mem
    have hr' : (0,y) ∈ H := by
      rcases hr with hr|rfl
      · simpa using right 1 y hr
      · exact H.zero_mem
    simpa using H.add_mem hl' hr'

/-- At distinct primes there are only the four coordinate subgroups. -/
theorem distinct_prime_subgroups (hpq : p ≠ q) (H : AddSubgroup (ZMod p × ZMod q)) :
    ∃ u v : Prop, ∀ x y, (x,y) ∈ H ↔ (u ∨ x=0) ∧ (v ∨ y=0) := by
  apply axis_form
  intro x y h
  have nz : (q : ZMod p) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp hd)
  have h' : ((q : ZMod p)*x,0) ∈ H := by simpa [nsmul_eq_mul] using H.nsmul_mem h q
  have h'' := H.nsmul_mem h' ((q : ZMod p)⁻¹).val
  have hl : (x,0) ∈ H := by simpa [nsmul_eq_mul,← mul_assoc,nz] using h''
  exact ⟨hl,by simpa using H.sub_mem h hl⟩

/-- At equal primes any subgroup outside the four coordinate cases is a line
of nonzero slope. -/
theorem equal_prime_subgroups (H : AddSubgroup (ZMod p × ZMod p)) :
    (∃ u v : Prop, ∀ x y, (x,y) ∈ H ↔ (u ∨ x=0) ∧ (v ∨ y=0)) ∨
    ∃ s : ZMod p, s ≠ 0 ∧ ∀ x y, (x,y) ∈ H ↔ y=s*x := by
  have scale (x y t : ZMod p) (h : (x,y) ∈ H) : (t*x,t*y) ∈ H := by
    simpa [nsmul_eq_mul] using H.nsmul_mem h t.val
  by_cases h : ∀ x y, (x,y) ∈ H → (x,0) ∈ H ∧ (0,y) ∈ H
  · exact Or.inl (axis_form H h)
  right
  push Not at h
  obtain ⟨x,y,hxy,hbad⟩ := h
  have hx : x ≠ 0 := by rintro rfl; exact hbad (by exact H.zero_mem) hxy
  have hy : y ≠ 0 := by rintro rfl; exact hbad hxy (by exact H.zero_mem)
  have vertical (t : ZMod p) (ht : (0,t) ∈ H) : t = 0 := by
    by_contra z
    have hy0 : (0,y) ∈ H := by simpa [div_mul_cancel₀ y z] using scale 0 t (y/t) ht
    exact hbad (by simpa using H.sub_mem hxy hy0) hy0
  let s := y/x
  refine ⟨s,div_ne_zero hy hx,?_⟩
  intro a b
  have e : (a,s*a) ∈ H := by
    have t := scale x y (a/x) hxy
    rw [div_mul_cancel₀ a hx] at t
    convert t using 2
    dsimp [s]
    ring
  constructor
  · intro hab
    have z := vertical (b-s*a) (by simpa using H.sub_mem hab e)
    exact sub_eq_zero.mp z
  · rintro rfl
    exact e
end Spriet.Converse
