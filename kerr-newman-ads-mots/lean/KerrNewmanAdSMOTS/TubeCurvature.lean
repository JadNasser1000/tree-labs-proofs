module
public import KerrNewmanAdSMOTS.NullVariation
public import Mathlib.Tactic.Linarith
/-! Coordinate curvature in a tube around a family of cuts. Coordinates
(v,s,y,φ) have outgoing normal ∂v on v=0 and deformation direction ∂s.
Only the central leaf has the normalized area metric diag(1/h,h).
No geodesic gauge, normal tangent coordinates or stationarity is required. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.TubeCurvature
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev First := Nat → Nat → Nat → ℝ
abbrev Second := Nat → Nat → Nat → Nat → ℝ

/-- The center values of h and of the lapse g_vs are one. The lapse is
axisymmetric on the central leaf. Lowercase subscripts below refer to y. -/
structure Corner where
  h₁ : ℝ
  h₂ : ℝ
  lapse₁ : ℝ
  lapse₂ : ℝ
  first : First
  second : Second

/-- Components of the metric restricted to the central leaf as functions
of y are g_vs=lapse, g_yy=1/h, g_φφ=h. -/
def leafFirst (c : Corner) (i j : Nat) := if i=0 ∧ j=1 then c.lapse₁ else
  if i=2 ∧ j=2 then -c.h₁ else if i=3 ∧ j=3 then c.h₁ else 0

def leafSecond (c : Corner) (i j : Nat) := if i=0 ∧ j=1 then c.lapse₂ else
  if i=2 ∧ j=2 then 2*c.h₁^2-c.h₂ else if i=3 ∧ j=3 then c.h₂ else 0

/-- Use symmetry of the metric and of second partial derivatives. On
v=0 the outgoing normal is null and orthogonal to all cuts. -/
def first (c : Corner) (k i j : Nat) :=
  let a := min i j; let b := max i j
  if k≥2 then (if k=2 then leafFirst c a b else 0)
  else if k=1 ∧ a=0 ∧ b≠1 then 0 else c.first k a b

def second (c : Corner) (k l i j : Nat) :=
  let d := min k l; let e := max k l; let a := min i j; let b := max i j
  if d≥2 then (if d=2 ∧ e=2 then leafSecond c a b else 0)
  else if d=1 ∧ a=0 ∧ b≠1 then 0 else c.second d e a b

def gamma (d : First) (a i j : Nat) := (d i a j+d j a i-d a i j)/2

/-- Coordinate Riemann tensor at the corner, using the inverse center
metric with g^vs=1 and both tangential inverse entries equal to one. -/
def riemann (d : First) (e : Second) (i j k l : Nat) :=
  (e j k i l+e i l j k-e j l i k-e i k j l)/2+
  let term a := gamma d a j k*gamma d (NullVariation.swapNull a) i l-
    gamma d a j l*gamma d (NullVariation.swapNull a) i k
  term 0+term 1+term 2+term 3

def ricci (d : First) (e : Second) (i j : Nat) :=
  riemann d e 0 i 1 j+riemann d e 1 i 0 j+riemann d e 2 i 2 j+riemann d e 3 i 3 j

def normalEinstein (d : First) (e : Second) := -ricci d e 0 1+
  (ricci d e 0 1+ricci d e 1 0+ricci d e 2 2+ricci d e 3 3)/2

/-- Direct derivative of tr(q⁻¹ ∂v q/2) along s at the center. -/
def expansionRate (d : First) (e : Second) :=
  (e 1 0 2 2+e 1 0 3 3-d 1 2 2*d 0 2 2-2*d 1 2 3*d 0 2 3-d 1 3 3*d 0 3 3)/2
def expansion (d : First) := (d 0 2 2+d 0 3 3)/2
def omegaX (c : Corner) := (c.lapse₁+c.first 0 1 2)/2
def omegaAngle (c : Corner) := c.first 0 1 3/2
def omegaX' (c : Corner) := (c.lapse₂+c.second 0 2 1 2)/2-c.lapse₁*omegaX c
def omegaAngle' (c : Corner) := c.second 0 3 1 3/2

/-- The term multiplying the outgoing expansion is the change of null
normalization. It cancels identically on every marginal cut. -/
theorem focusing (c : Corner) (mots : expansion (first c)=0) :
    expansionRate (first c) (second c) =
    -(c.lapse₂+c.h₁*c.lapse₁)+2*omegaX c*c.lapse₁+
    (-c.h₂/2-(omegaX c)^2-(omegaAngle c)^2+
      (c.h₁*omegaX c+omegaX' c+omegaAngle' c)-normalEinstein (first c) (second c)) := by
  simp only [expansion,first] at mots
  norm_num [Nat.min_def,Nat.max_def] at mots
  dsimp [expansionRate,omegaX',omegaAngle',omegaX,omegaAngle,normalEinstein,ricci,riemann,
    gamma,NullVariation.swapNull,first,second,leafFirst,leafSecond]
  norm_num [Nat.min_def,Nat.max_def]
  rw [show c.first 0 2 2 = -c.first 0 3 3 by linarith only [mots]]; ring

end KerrNewmanAdSMOTS.TubeCurvature
