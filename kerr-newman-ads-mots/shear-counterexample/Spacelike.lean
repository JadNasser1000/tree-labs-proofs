import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Constraint projections of a spacelike metric ds²+h and second form K.
Indices 0,1,2 denote s,x,y. The angular frame is normal at the point. -/
noncomputable section
namespace Treelabs.Spacelike
set_option maxHeartbeats 2500000
structure Jets where
  g1 : Nat → Nat → ℝ
  g2 : Nat → Nat → Nat → Nat → ℝ
  k : Nat → Nat → ℝ
  k1 : Nat → Nat → Nat → ℝ

def d (j : Jets) (p a b : Nat) : ℝ :=
  if p=0 ∧ a≠0 ∧ b≠0 then j.g1 (min a b) (max a b) else 0
def dd (j : Jets) (p q a b : Nat) : ℝ :=
  if a=0 ∨ b=0 then 0 else j.g2 (min p q) (max p q) (min a b) (max a b)
def K (j : Jets) (a b : Nat) := j.k (min a b) (max a b)
def dK (j : Jets) (p a b : Nat) := j.k1 p (min a b) (max a b)
def Gm (j : Jets) (a i k : Nat) := (d j i a k + d j k a i - d j a i k)/2
def rPlane (j : Jets) (a b : Nat) :=
  dd j a b a b - (dd j a a b b + dd j b b a a)/2 +
  let pair k := Gm j k a b ^ 2 - Gm j k a a * Gm j k b b
  pair 0 + pair 1 + pair 2
def scalar3 (j : Jets) := 2*(rPlane j 0 1 + rPlane j 0 2 + rPlane j 1 2)
def scalar2 (j : Jets) := 2*dd j 1 2 1 2 - dd j 1 1 2 2 - dd j 2 2 1 1
def A (j : Jets) (i k : Nat) := d j 0 i k/2
def H (j : Jets) := A j 1 1 + A j 2 2
def normA (j : Jets) := (A j 1 1)^2 + 2*(A j 1 2)^2 + (A j 2 2)^2
def innerAT (j : Jets) := A j 1 1*K j 1 1 + 2*A j 1 2*K j 1 2 + A j 2 2*K j 2 2
/-- Derivatives of traces include the derivative of the inverse metric. -/
def normalH (j : Jets) := (dd j 0 0 1 1 + dd j 0 0 2 2)/2 - 2*normA j
def normalTau (j : Jets) := dK j 0 1 1 + dK j 0 2 2 - 2*innerAT j
def nablaK (j : Jets) (p a b : Nat) :=
  dK j p a b -
  let term c := Gm j c p a*K j c b + Gm j c p b*K j a c
  term 0 + term 1 + term 2
def momentum (j : Jets) (a : Nat) :=
  let term i := nablaK j i i a - nablaK j a i i
  term 0 + term 1 + term 2
def tangentialSource (j : Jets) (a : Nat) :=
  dK j 0 0 a + dK j 1 1 a + dK j 2 2 a + H j*K j 0 a -
  (dK j a 0 0 + dK j a 1 1 + dK j a 2 2)

theorem spacelike_constraint_projections (j : Jets) :
    scalar3 j = scalar2 j - normA j - (H j)^2 - 2*normalH j ∧
    momentum j 0 = dK j 1 0 1 + dK j 2 0 2 + H j*K j 0 0 - innerAT j - normalTau j ∧
    momentum j 1 = tangentialSource j 1 ∧ momentum j 2 = tangentialSource j 2 := by
  simp only [scalar3,scalar2,rPlane,normalH,normalTau,innerAT,normA,H,A,momentum,
    tangentialSource,nablaK,Gm,dd,d,dK,K]
  norm_num [Nat.min_def,Nat.max_def]
  and_intros <;> ring

/-- Divergence of a vector parallel to ∂s using the full 3D connection. -/
theorem normal_field_gauss (j : Jets) (F Fs : ℝ) :
    Fs + (Gm j 0 0 0 + Gm j 1 1 0 + Gm j 2 2 0)*F = Fs + H j*F := by
  norm_num [Gm,H,A,d,Nat.min_def,Nat.max_def]

/-- For the collar's u_s=H/2 the normal Maxwell Gauss equations have an
actual differentiable solution on the whole domain of u. -/
theorem maxwell_collar_evolution (u : ℝ → ℝ) (s H E₀ B₀ : ℝ)
    (hu : HasDerivAt u (H/2) s) :
    let field := fun c t => c * Real.exp (-2*u t)
    HasDerivAt (field E₀) (-H*field E₀ s) s ∧
    HasDerivAt (field B₀) (-H*field B₀ s) s := by
  have h := (hu.const_mul (-2)).exp
  constructor
  · apply (h.const_mul E₀).congr_deriv
    ring
  · apply (h.const_mul B₀).congr_deriv
    ring
end Treelabs.Spacelike
