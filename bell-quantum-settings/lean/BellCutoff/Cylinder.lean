module
public import BellCutoff.Partition
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace BellCutoff.Partition
noncomputable instance (n a : Nat) : Fintype (Cell n a) := Fintype.ofFinite _

noncomputable section

/-- Whether response j disagrees with one of the fixed coordinates of c. -/
def mismatch {n a} (c : Cell n a) (s : X n → A a) (j : X n) : Prop :=
  match c with
  | .inl i => j ≠ i ∧ s j ≠ (if j = pred i then 1 else 0)
  | .inr p => s j ≠ p.val j

def errors {n a} (c : Cell n a) (s : X n → A a) : Nat := by
  classical exact (Finset.univ.filter (mismatch c s)).card

theorem errors_zero {n a} (c : Cell n a) (s : X n → A a) :
    errors c s = 0 ↔ ∀ j, ¬ mismatch c s j := by
  classical
  simp [errors]

theorem on_line {n a} (i : X n) (s : X n → A a) :
    errors (Sum.inl i : Cell n a) s = 0 ↔ line i (s i) = s := by
  refine (errors_zero (Sum.inl i : Cell n a) s).trans ?_
  constructor
  · intro h
    funext j
    by_cases e : j = i
    · simp [line,e]
    · have := h j
      simpa [mismatch,e,line,eq_comm] using this
  · intro h j
    by_cases e : j = i
    · simp [mismatch,e]
    · simpa [line,mismatch,e,eq_comm] using congrFun h j

theorem on_single {n a} (p : {s : X n → A a // s ∉ Set.range (fun q : X n × A a => line q.1 q.2)})
    (s : X n → A a) : errors (Sum.inr p : Cell n a) s = 0 ↔ s = p.val := by
  refine (errors_zero (Sum.inr p : Cell n a) s).trans ?_
  simp [mismatch,funext_iff]

theorem unique_cell {n a} (s : X n → A a) : ∃! c : Cell n a, errors c s = 0 := by
  classical
  by_cases h : s ∈ Set.range (fun q : X n × A a => line q.1 q.2)
  · obtain ⟨⟨i,v⟩,rfl⟩ := h
    refine ⟨Sum.inl i,(on_line _ _).2 (by simp [line]),?_⟩
    rintro (j|p) hj
    · have eq := (on_line _ _).1 hj
      have he := @lines_inj n a (j,_) (i,v) eq
      exact congrArg Sum.inl (congrArg Prod.fst he)
    · exact (p.property ⟨(i,v),(on_single _ _).1 hj⟩).elim
  · refine ⟨Sum.inr ⟨s,h⟩,(on_single _ _).2 rfl,?_⟩
    rintro (i|p) hp
    · exact (h ⟨(i,s i),(on_line _ _).1 hp⟩).elim
    · exact congrArg Sum.inr (Subtype.ext ((on_single _ _).1 hp).symm)

def summand {n a} (s : X n → A a) (b : Cell n a → Bool) (c : Cell n a) : ℤ :=
  if b c then 1 - (errors c s : ℤ) else 0

/-- Local bound for each deterministic response string and every Bob response
on the whole alphabet. Its convex extension is the cylinder Bell inequality. -/
theorem local_bound {n a} (s : X n → A a) (b : Cell n a → Bool) :
    ∑ c : Cell n a, summand s b c ≤ 1 := by
  classical
  obtain ⟨c,hc,unique⟩ := unique_cell s
  calc
    _ ≤ ∑ j : Cell n a, if j=c then (1:ℤ) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases e : j=c
      · subst j; simp [summand,hc]; split <;> decide
      · have he : errors j s ≠ 0 := fun h => e (unique j h)
        simp only [summand, ite_eq_right_iff.mpr (fun h => (e h).elim)]
        split <;> omega
    _ = 1 := by simp

end
end BellCutoff.Partition
