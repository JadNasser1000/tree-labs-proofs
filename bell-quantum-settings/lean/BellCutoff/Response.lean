module
public import BellCutoff.Saturation
public import BellCutoff.Scenario
@[expose] public section
namespace BellCutoff.Coordinates
noncomputable section
variable {I A Y : Type*} [Fintype I] [Fintype A] [Fintype Y]
  [DecidableEq I] [DecidableEq A] [DecidableEq Y]

def response (F : Space I A Y →ₗ[ℝ] ℝ) (y : Option Y) (i : I) : Option A → ℝ
  | none => 0
  | some a => weight F (y,some (i,a))

def row (F : Space I A Y →ₗ[ℝ] ℝ) (y : Option Y) (s : I → Option A) :=
  weight F (y,none) + additiveValue (response F y) s

omit [Fintype Y] in
theorem row_eq (F : Space I A Y →ₗ[ℝ] ℝ) (y : Option Y) (s : I → Option A) :
    ∑ x : Axis I A, alice s x * weight F (y,x) = row F y s := by
  classical
  have h (i : I) : ∑ a : A, alice s (some (i,a)) * weight F (y,some (i,a)) =
      response F y i (s i) := by
    cases e : s i with
    | none => simp [alice,e,response]
    | some a => simp [alice,e,response,ite_mul]
  simp only [Axis, Fintype.sum_option,Fintype.sum_prod_type,h]
  simp [alice,row,additiveValue]

theorem evaluated (F : Space I A Y →ₗ[ℝ] ℝ) (s : I → Option A) (b : Y → Bool) :
    F (vertex s b) = Saturation.eval (row F none) (fun y => row F (some y)) s b := by
  rw [linear_evaluation,Fintype.sum_prod_type,Fintype.sum_option]
  have h (y : Option Y) : ∑ x, vertex s b (y,x) * weight F (y,x) = bob b y * row F y s := by
    rw [← row_eq,Finset.mul_sum]; apply Finset.sum_congr rfl
    intro x _; simp [vertex,mul_assoc]
  simp_rw [h]
  simp only [bob,one_mul,Saturation.eval]
  congr 1
  apply Finset.sum_congr rfl
  intro y _; cases b y <;> simp

omit [Fintype Y] in
theorem missing_row (d : Y) (F : Space I A (Retain d) →ₗ[ℝ] ℝ)
    (s : I → Option A) : row (F.comp (drop d)) (some d) s = 0 := by
  have h (a : Axis I A) : drop d (atomic (some d,a)) = 0 := by
    funext k
    rcases k with ⟨_ | ⟨y,hy⟩,x⟩ <;> simp_all [drop,atomic]
  rw [← row_eq]
  simp [weight, h]

/-- A deterministic Bob strategy on the retained settings always extends. -/
def extendReply (d : Y) (b : Retain d → Bool) (y : Y) :=
  if h : y ≠ d then b ⟨y,h⟩ else false

omit [Fintype I] [Fintype A] [Fintype Y] [DecidableEq I] in
theorem extend_drop (d : Y) (b : Retain d → Bool) (s : I → Option A) :
    drop d (vertex s (extendReply d b)) = vertex s b := by
  rw [drop_vertex]; congr 1; funext y; simp [extendReply,y.property]

end
end BellCutoff.Coordinates
