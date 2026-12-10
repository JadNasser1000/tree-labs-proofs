import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Formal normal series for the analytic spacelike collar in RESULT.md.
Coefficients are ordinary (non-factorial) power-series coefficients and
are functions on a two-dimensional angular chart. -/
noncomputable section
namespace Treelabs.Collar
abbrev Axis := Fin 2
abbrev Chart := Axis → ℝ
abbrev Scalar := Chart → ℝ
abbrev Series := Nat → Scalar
inductive Slot where
  | u | h | tau | p (i : Axis) | w (i : Axis) | e | b | z | v
  deriving DecidableEq
abbrev Data := Slot → Scalar
abbrev History := Nat → Data

/-- A fixed angular partial on coefficients. -/
def angularD (i : Axis) (f : Scalar) (y : Chart) :=
  fderiv ℝ f y (Pi.single i 1)

inductive Expr where
  | known (f : Series)
  | var (s : Slot)
  | add (u v : Expr)
  | neg (u : Expr)
  | mul (u v : Expr)
  | dx (i : Axis) (u : Expr)

namespace Expr
instance : Add Expr := ⟨add⟩
instance : Neg Expr := ⟨neg⟩
instance : Mul Expr := ⟨mul⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
def num (c : ℝ) := known (fun n _ => if n=0 then c else 0)
def coeff : Expr → History → Nat → Scalar
  | known f, _, n => f n
  | var s, U, n => U n s
  | add a b, U, n => coeff a U n + coeff b U n
  | neg a, U, n => -coeff a U n
  | mul a b, U, n => fun y => ∑ k ∈ Finset.range (n+1), coeff a U k y * coeff b U (n-k) y
  | dx i a, U, n => angularD i (coeff a U n)

theorem coeff_congr (P : Expr) (U V : History) (n : Nat)
    (h : ∀ k ≤ n, U k = V k) : coeff P U n = coeff P V n := by
  induction P generalizing n with
  | known => rfl
  | var s => simp only [coeff,h n le_rfl]
  | add a b ha hb => simp only [coeff,ha n h,hb n h]
  | neg a ha => simp only [coeff,ha n h]
  | dx i a ha => simp only [coeff,ha n h]
  | mul a b ha hb =>
    funext y
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [ha k (fun j hj => h j (hj.trans hkn)),
        hb (n-k) (fun j hj => h j (hj.trans (Nat.sub_le _ _)))]

end Expr
open Expr

/-- Fixed inputs from ĝ=h(exp(2sD)·,·), its inverse/connection/scalar
curvature, the initial trace-free mixed velocity D and covariant T seed.
Each is its normal Taylor series on the angular chart. -/
structure Background where
  metric : Axis → Axis → Series
  inv : Axis → Axis → Series
  conn : Axis → Axis → Axis → Series
  scalar : Series
  velocity : Axis → Axis → Series
  tangential : Axis → Axis → Series
  cosmological : ℝ

def sum2 (a : Axis → Expr) := a 0 + a 1
def delta (i j : Axis) := num (if i=j then 1 else 0)
def half := num (1/2)
def raised (d : Background) (i j : Axis) := var .v * known (d.inv i j)
def mixedA (d : Background) (i j : Axis) :=
  half * var .h * delta i j + known (d.velocity i j)
def baseT (d : Background) (i j : Axis) :=
  sum2 fun k => raised d i k * known (d.tangential k j)
def mixedT (d : Background) (i j : Axis) :=
  baseT d i j + half*(var .tau - sum2 (fun k => baseT d k k))*delta i j
def gamma (d : Background) (k i j : Axis) :=
  known (d.conn k i j) + delta k i * var (.p j) + delta k j * var (.p i) -
  known (d.metric i j) * sum2 (fun l => known (d.inv k l) * var (.p l))
def lapHat (d : Background) :=
  sum2 fun i => sum2 fun j => known (d.inv i j) *
    (dx i (var (.p j)) - sum2 (fun k => known (d.conn k i j) * var (.p k)))
def divW (d : Background) :=
  sum2 fun i => sum2 fun j => raised d i j *
    (dx i (var (.w j)) - sum2 (fun k => gamma d k i j * var (.w k)))
def divT (d : Background) (a : Axis) :=
  sum2 fun i => dx i (mixedT d i a) + sum2 (fun k =>
    gamma d i i k * mixedT d k a - gamma d k i a * mixedT d i k)
def pairTrace (a b : Axis → Axis → Expr) := sum2 fun i => sum2 fun j => a i j * b j i
def wNorm (d : Background) :=
  sum2 fun i => sum2 fun j => raised d i j * var (.w i) * var (.w j)

/-- The collar of RESULT.md uses c=K_ss=0. v=exp(-2u) and z=exp(2u)
make each right hand side a differential polynomial in chart functions. -/
def rhs (d : Background) : Slot → Expr
  | .u => half * var .h
  | .p i => half * dx i (var .h)
  | .z => var .h * var .z
  | .v => -(var .h * var .v)
  | .h => half * (var .v * (known d.scalar - num 2 * lapHat d) -
      pairTrace (mixedA d) (mixedA d) - var .h * var .h + var .tau * var .tau -
      num 2 * wNorm d - pairTrace (mixedT d) (mixedT d) -
      num (2*d.cosmological) - num 2 * (var .e * var .e + var .b * var .b))
  | .tau => divW d - pairTrace (mixedA d) (mixedT d)
  | .w i => dx i (var .tau) - divT d i - var .h * var (.w i)
  | .e => -(var .h * var .e)
  | .b => -(var .h * var .b)

/-- Construct coefficient n+1 from the coefficients through n. -/
def stage (P : Slot → Expr) (initial : Data) : Nat → History
  | 0 => fun _ => initial
  | n+1 => let prev := stage P initial n
           fun k => if k = n+1 then fun i y => coeff (P i) prev n y / ((n:ℝ)+1)
                    else prev k

def solution (P : Slot → Expr) (initial : Data) : History :=
  fun k => stage P initial k k

private theorem stage_agrees (P : Slot → Expr) (initial : Data) (n k : Nat) (hk : k ≤ n) :
    stage P initial n k = solution P initial k := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; rfl
  | succ n ih =>
    by_cases he : k=n+1
    · subst k; rfl
    · simp only [stage,he,ite_false]; exact ih (Nat.le_of_lt_succ (lt_of_le_of_ne hk he))

def Solves (P : Slot → Expr) (initial : Data) (U : History) : Prop :=
  U 0 = initial ∧ ∀ (n : Nat) i y, ((n:ℝ)+1)*U (n+1) i y = coeff (P i) U n y

theorem formal_collar_existence_unique (d : Background) (initial : Data) :
    ∃! U : History, Solves (rhs d) initial U := by
  let P := rhs d
  refine ⟨solution P initial, ⟨rfl,?_⟩,?_⟩
  · intro n i y
    change ((n:ℝ)+1)*(stage P initial (n+1) (n+1) i y) = _
    simp only [stage,ite_true]
    rw [coeff_congr (P i) _ _ n (stage_agrees P initial n)]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    rfl
  · rintro V ⟨h0,hstep⟩
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact h0
      | succ n =>
        funext i y
        have e := hstep n i y
        change V (n+1) i y = stage P initial (n+1) (n+1) i y
        simp only [stage,ite_true]
        rw [← coeff_congr (P i) V (stage P initial n) n (fun k hk =>
          (ih k (Nat.lt_succ_of_le hk)).trans (stage_agrees P initial n k hk).symm)]
        have hn : (n:ℝ)+1 ≠ 0 := by positivity
        apply (eq_div_iff hn).2
        simpa only [mul_comm] using e

/-- Corner values in the conformal gauge. The two traces, normal
connection and both normal Maxwell fields come from the prescribed data. -/
def corner (H τ E B : Scalar) (w : Axis → Scalar) : Data
  | .u | .p _ => fun _ => 0
  | .z | .v => fun _ => 1
  | .h => H
  | .tau => τ
  | .w i => w i
  | .e => E
  | .b => B

theorem prescribed_formal_collar (d : Background) (H τ E B : Scalar) (w : Axis → Scalar) :
    ∃! U : History, Solves (rhs d) (corner H τ E B w) U :=
  formal_collar_existence_unique _ _

end Treelabs.Collar
