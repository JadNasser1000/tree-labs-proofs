import Collar
import Nagumo

/-! The same constraint equations can be evaluated in an arbitrary algebra.
The compatibility theorem below recovers the original formal expression. -/
noncomputable section
namespace Treelabs.CollarProgram
abbrev Axis := Collar.Axis
abbrev Slot := Collar.Slot
abbrev Profile := (ℂ × Nagumo.Point) → ℂ

structure Coeffs (α : Type) where
  metric : Axis → Axis → α
  inv : Axis → Axis → α
  conn : Axis → Axis → Axis → α
  scalar : α
  velocity : Axis → Axis → α
  tangential : Axis → Axis → α
  cosmological : ℝ

structure Ops (α : Type) where
  var : Slot → α
  num : ℝ → α
  dx : Axis → α → α

namespace System
variable {α : Type} [Add α] [Mul α] [Neg α] [Sub α]
def sum2 (a : Axis → α) := a 0 + a 1
def delta (O : Ops α) (i j : Axis) := O.num (if i=j then 1 else 0)
def half (O : Ops α) := O.num (1/2)
def raised (O : Ops α) (d : Coeffs α) (i j : Axis) := O.var .v * (d.inv i j)
def mixedA (O : Ops α) (d : Coeffs α) (i j : Axis) :=
  half O * O.var .h * delta O i j + (d.velocity i j)
def baseT (O : Ops α) (d : Coeffs α) (i j : Axis) :=
  sum2 fun k => raised O d i k * (d.tangential k j)
def mixedT (O : Ops α) (d : Coeffs α) (i j : Axis) :=
  baseT O d i j + half O*(O.var .tau - sum2 (fun k => baseT O d k k))*delta O i j
def gamma (O : Ops α) (d : Coeffs α) (k i j : Axis) :=
  (d.conn k i j) + delta O k i * O.var (.p j) + delta O k j * O.var (.p i) -
  (d.metric i j) * sum2 (fun l => (d.inv k l) * O.var (.p l))
def lapHat (O : Ops α) (d : Coeffs α) :=
  sum2 fun i => sum2 fun j => (d.inv i j) *
    (O.dx i (O.var (.p j)) - sum2 (fun k => (d.conn k i j) * O.var (.p k)))
def divW (O : Ops α) (d : Coeffs α) :=
  sum2 fun i => sum2 fun j => raised O d i j *
    (O.dx i (O.var (.w j)) - sum2 (fun k => gamma O d k i j * O.var (.w k)))
def divT (O : Ops α) (d : Coeffs α) (a : Axis) :=
  sum2 fun i => O.dx i (mixedT O d i a) + sum2 (fun k =>
    gamma O d i i k * mixedT O d k a - gamma O d k i a * mixedT O d i k)
def pairTrace (a b : Axis → Axis → α) := sum2 fun i => sum2 fun j => a i j * b j i
def wNorm (O : Ops α) (d : Coeffs α) :=
  sum2 fun i => sum2 fun j => raised O d i j * O.var (.w i) * O.var (.w j)

/-- The collar of RESULT.md uses c=K_ss=0. v=exp(-2u) and z=exp(2u)
make each right hand side a differential polynomial in chart functions. -/
def rhs (O : Ops α) (d : Coeffs α) : Slot → α
  | .u => half O * O.var .h
  | .p i => half O * O.dx i (O.var .h)
  | .z => O.var .h * O.var .z
  | .v => -(O.var .h * O.var .v)
  | .h => half O * (O.var .v * (d.scalar - O.num 2 * lapHat O d) -
      pairTrace (mixedA O d) (mixedA O d) - O.var .h * O.var .h + O.var .tau * O.var .tau -
      O.num 2 * wNorm O d - pairTrace (mixedT O d) (mixedT O d) -
      O.num (2*d.cosmological) - O.num 2 * (O.var .e * O.var .e + O.var .b * O.var .b))
  | .tau => divW O d - pairTrace (mixedA O d) (mixedT O d)
  | .w i => O.dx i (O.var .tau) - divT O d i - O.var .h * O.var (.w i)
  | .e => -(O.var .h * O.var .e)
  | .b => -(O.var .h * O.var .b)


end System

def oldData (d : Collar.Background) : Coeffs Collar.Expr where
  metric i j := .known (d.metric i j)
  inv i j := .known (d.inv i j)
  conn k i j := .known (d.conn k i j)
  scalar := .known d.scalar
  velocity i j := .known (d.velocity i j)
  tangential i j := .known (d.tangential i j)
  cosmological := d.cosmological

theorem original_equations (d : Collar.Background) (i : Slot) :
    System.rhs ⟨Collar.Expr.var,Collar.Expr.num,Collar.Expr.dx⟩ (oldData d) i = Collar.rhs d i := by
  cases i <;> rfl

abbrev Series := Profile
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
def num (c : ℝ) : Expr := .known fun _ => c
end Expr
abbrev Background := Coeffs Series
def ops : Ops Expr := ⟨Expr.var,Expr.num,Expr.dx⟩
def fields (d : Background) : Coeffs Expr where
  metric i j := .known (d.metric i j)
  inv i j := .known (d.inv i j)
  conn k i j := .known (d.conn k i j)
  scalar := .known d.scalar
  velocity i j := .known (d.velocity i j)
  tangential i j := .known (d.tangential i j)
  cosmological := d.cosmological
abbrev sum2 := @System.sum2 Expr _
abbrev pairTrace := @System.pairTrace Expr _ _
abbrev delta := System.delta ops
abbrev half := System.half ops
abbrev raised (d : Background) := System.raised ops (fields d)
abbrev mixedA (d : Background) := System.mixedA ops (fields d)
abbrev baseT (d : Background) := System.baseT ops (fields d)
abbrev mixedT (d : Background) := System.mixedT ops (fields d)
abbrev gamma (d : Background) := System.gamma ops (fields d)
abbrev lapHat (d : Background) := System.lapHat ops (fields d)
abbrev divW (d : Background) := System.divW ops (fields d)
abbrev divT (d : Background) := System.divT ops (fields d)
abbrev wNorm (d : Background) := System.wNorm ops (fields d)
abbrev rhs (d : Background) := System.rhs ops (fields d)
end Treelabs.CollarProgram
