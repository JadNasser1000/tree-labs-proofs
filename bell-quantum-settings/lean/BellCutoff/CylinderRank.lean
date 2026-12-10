module
public import BellCutoff.Saturation
@[expose] public section
namespace BellCutoff.Partition
open BellCutoff.Saturation
noncomputable section
variable {n a : Nat}
local instance : DecidableEq (Cell n a) := Classical.decEq _
abbrev StringOf (n a : Nat) := X n → A a

def base (c : Cell n a) : StringOf n a := match c with
  | .inl i => line i 0
  | .inr p => p.val

def fixed (c : Cell n a) : Finset (X n) := match c with
  | .inl i => Finset.univ.erase i
  | .inr _ => Finset.univ

theorem fixed_nonempty (c : Cell n a) : (fixed c).Nonempty := by
  cases c with
  | inl i => exact ⟨pred i,Finset.mem_erase.mpr ⟨pred_ne i,Finset.mem_univ _⟩⟩
  | inr p => exact ⟨0,Finset.mem_univ _⟩

theorem mismatch_iff (c : Cell n a) (s : StringOf n a) (j : X n) :
    mismatch c s j ↔ j ∈ fixed c ∧ s j ≠ base c j := by
  cases c with
  | inl i => by_cases h : j=i <;> simp [base,fixed,mismatch,line,h]
  | inr p => simp [base,fixed,mismatch]

def ell (c : Cell n a) (s : StringOf n a) : ℝ := (errors c s : ℝ) - 1

theorem errors_real (c : Cell n a) (s : StringOf n a) :
    (errors c s : ℝ) = ∑ j ∈ fixed c, if s j=base c j then (0:ℝ) else 1 := by
  classical
  have eq : Finset.univ.filter (mismatch c s) = (fixed c).filter (fun j => s j ≠ base c j) := by
    ext j; simp [mismatch_iff]
  rw [errors,eq,Finset.card_eq_sum_ones, Nat.cast_sum,Finset.sum_filter]
  simp

theorem tie_ell (c : Cell n a) (s : StringOf n a) (h : Tie (fixed c) (base c) s) : ell c s = 0 := by
  classical
  obtain ⟨i,hi,neq,same⟩ := h
  have hu : Finset.univ.filter (mismatch c s) = {i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,mismatch_iff]
    constructor
    · rintro ⟨hj,ne⟩; exact Classical.byContradiction fun e => ne (same j hj e)
    · rintro rfl; exact ⟨hi,neq⟩
  simp [ell,errors,hu]

theorem base_zero (c : Cell n a) : errors c (base c) = 0 := by
  rw [errors_zero]; simp [mismatch_iff]

theorem cell_ties (c : Cell n a) (z : ℝ) (v : X n → A a → ℝ)
    (ties : ∀ s, ell c s = 0 → z + additiveValue v s = 0) :
    ∃ k : ℝ, ∀ s, z + additiveValue v s = k * ell c s := by
  let w (i : X n) (u : A a) := v i u - v i (base c i)
  let t := z + additiveValue v (base c)
  have center (s : StringOf n a) : t + additiveValue w s = z + additiveValue v s := by
    simp [t,w,additiveValue,Finset.sum_sub_distrib]
  have norm (i) : w i (base c i) = 0 := sub_self _
  refine ⟨-t,fun s => ?_⟩
  have h := tie_rigidity (fixed c) (fixed_nonempty c) (base c) w t norm
    (fun s hs => (center s).trans (ties s (tie_ell c s hs))) s
  rw [← center, h, ← errors_real]; unfold ell; ring

theorem cell_coupling (z : ℝ) (v : X n → A a → ℝ) (k : Cell n a → ℝ)
    (h : ∀ s : StringOf n a, z + additiveValue v s + ∑ y, k y * min (ell y s) 0 = 0) :
    ∀ c d, k c = k d := by
  classical
  have val (s : StringOf n a) (c : Cell n a) (hc : errors c s = 0) :
      z + additiveValue v s = k c := by
    obtain ⟨p,_,unique⟩ := unique_cell s
    have sum : (∑ y, k y * min (ell y s) 0) = -k c := by
      rw [Finset.sum_eq_single c]
      · simp [ell,hc]
      · intro b _ hbc
        have positive : 1 ≤ errors b s := Nat.one_le_iff_ne_zero.mpr
          (fun hb => hbc ((unique b hb).trans (unique c hc).symm))
        have nonneg : 0 ≤ ell b s := by
          unfold ell; exact sub_nonneg.mpr (by exact_mod_cast positive)
        simp [min_eq_right nonneg]
      · simp
    have e := h s; rw [sum] at e; linarith
  have on (i : X n) (u : A a) : errors (Sum.inl i : Cell n a) (line i u) = 0 :=
    (on_line _ _).2 (by simp [line])
  have fixedLines (i : X n) (u w : A a) : additiveValue v (line i u) = additiveValue v (line i w) := by
    linarith [val _ _ (on i u),val _ _ (on i w)]
  intro c d
  rw [← val _ _ (base_zero c), ← val _ _ (base_zero d),lines_force_constant v fixedLines (base c) (base d)]

/-- The actual cylinder coefficients satisfy the deletion rigidity conditions
for all input and output counts in this family. -/
theorem cylinder_deletion (d : Cell n a) (z : ℝ) (v : X n → A a → ℝ)
    (cst : Cell n a → ℝ) (coeff : Cell n a → X n → A a → ℝ)
    (g : StringOf n a → ℝ)
    (h : Cell n a → StringOf n a → ℝ)
    (hg : ∀ s, g s = z + additiveValue v s)
    (hh : ∀ c s, h c s = cst c + additiveValue (coeff c) s)
    (atBest : ∀ s, eval g h s (best ell s) = 0)
    (atSwitch : ∀ s c, ell c s = 0 → eval g h s (Function.update (best ell s) c true) = 0)
    (omits : ∀ s, h d s = 0) : (∀ s, g s = 0) ∧ ∀ c s, h c s = 0 := by
  apply deletion_annihilator ell h g d atBest atSwitch omits
  · exact ⟨base d,by simp [ell,base_zero]⟩
  · intro c hc
    simpa only [hh] using cell_ties c (cst c) (coeff c) (by simpa only [hh] using hc)
  · intro k hk; exact cell_coupling z v k (by simpa only [hg] using hk)

end
end BellCutoff.Partition
