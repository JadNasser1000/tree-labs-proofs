module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp

/-!
# The past-null first variation of the outgoing expansion does not see the shear

Jet-level computation in Gaussian null coordinates. For a cut `r = t b(x, y)` displaced along
the past-null direction `-ℓ` from a surface with `θ_k = 0`, the `t`-derivative of the outgoing
null expansion at `t = 0` is

`-Δb + 2 ω·Db + (K + div ω - |ω|² - G(k, ℓ)) b`

(`outward_null_first_variation`), where `K` is the Gauss curvature. The outgoing shear does
not occur: `same_variation_after_shear_change` changes the shear by an arbitrary trace-free
amount, keeping `θ_k`, `K`, `ω`, `div ω` and `G(k, ℓ)` fixed, and the variation is unchanged.

Scope: the input is a metric 2-jet at one point in a Gaussian null chart. No field equation
is imposed, and no chart is constructed here.
-/

/-! Pointwise Gaussian null coordinates (v,r,x,y)=(0,1,2,3).
At the center k=∂v, ℓ=−∂r; angular coordinates are Riemann normal.
All sums below have dimension two or four. Metric and first-coordD curves
may have arbitrary higher order remainder; only the indicated jets are used. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.NullVariation
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The independent first and second derivatives of the metric. Only the
entries used in dg and ddg matter. No field equation is imposed. -/
structure MetricJet where
  first : Nat → Nat → Nat → ℝ
  second : Nat → Nat → Nat → Nat → ℝ

def g (i j : Nat) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (2 ≤ i ∧ i = j) then 1 else 0

def dg (m : MetricJet) (p i j : Nat) : ℝ :=
  if i = 1 ∨ j = 1 then 0
  else if i = 0 ∨ j = 0 then
    if p = 1 then m.first p (min i j) (max i j) else 0
  else if p ≤ 1 then m.first p (min i j) (max i j) else 0

def ddg (m : MetricJet) (p q i j : Nat) : ℝ :=
  if i = 1 ∨ j = 1 then 0
  else if (i = 0 ∨ j = 0) ∧ p ≠ 1 ∧ q ≠ 1 then 0
  else m.second (min p q) (max p q) (min i j) (max i j)

def swapNull : Nat → Nat | 0 => 1 | 1 => 0 | i => i

def lowerGamma (m : MetricJet) (a i j : Nat) : ℝ :=
  (dg m i a j + dg m j a i - dg m a i j)/2

/-- Coordinate formula for covariant Riemann curvature, positive on round
spheres. The quadratic terms contract with the inverse corner metric. -/
def riemann (m : MetricJet) (i j k l : Nat) : ℝ :=
  (ddg m j k i l + ddg m i l j k - ddg m j l i k - ddg m i k j l)/2 +
  let term a := lowerGamma m a j k * lowerGamma m (swapNull a) i l -
                lowerGamma m a j l * lowerGamma m (swapNull a) i k
  term 0 + term 1 + term 2 + term 3

def ricci (m : MetricJet) (i j : Nat) : ℝ :=
  riemann m 0 i 1 j + riemann m 1 i 0 j + riemann m 2 i 2 j + riemann m 3 i 3 j

def einsteinKL (m : MetricJet) : ℝ :=
  -ricci m 0 1 + (ricci m 0 1 + ricci m 1 0 + ricci m 2 2 + ricci m 3 3)/2

/-- Sectional curvature of the two-dimensional induced metric in its own
normal chart. Its intrinsic Christoffel symbols vanish at the center. -/
def gauss (m : MetricJet) : ℝ :=
  ddg m 2 3 2 3 - (ddg m 2 2 3 3 + ddg m 3 3 2 2)/2

def omega (m : MetricJet) (a : Nat) := lowerGamma m 1 a 0
def divOmega (m : MetricJet) : ℝ := -(ddg m 1 2 0 2 + ddg m 1 3 0 3)/2

def outgoingTrace (m : MetricJet) : ℝ := (dg m 0 2 2 + dg m 0 3 3)/2
def radialTrace (m : MetricJet) : ℝ := (dg m 1 2 2 + dg m 1 3 3)/2

/-- Metric expression obtained by differentiating the cut at constant speed. -/
def radialCoefficient (m : MetricJet) : ℝ :=
  2 * divOmega m + (ddg m 0 1 2 2 + ddg m 0 1 3 3)/2 -
  dg m 1 0 0 * radialTrace m / 2 -
  (dg m 1 2 2 * dg m 0 2 2 + 2 * dg m 1 2 3 * dg m 0 2 3 +
   dg m 1 3 3 * dg m 0 3 3)/2

theorem contracted_curvature (m : MetricJet) :
    radialCoefficient m = gauss m + divOmega m - omega m 2 ^ 2 - omega m 3 ^ 2 -
      einsteinKL m - outgoingTrace m * radialTrace m := by
  dsimp [radialCoefficient,gauss,divOmega,omega,einsteinKL,ricci,riemann,
    lowerGamma,swapNull,outgoingTrace,radialTrace,ddg,dg]
  norm_num [Nat.min_def,Nat.max_def]
  ring

/-- Actual differentiable germs, carrying a certified value and derivative at
zero. Arithmetic below is pointwise arithmetic of real functions. -/
structure Curve where
  fn : ℝ → ℝ
  base : ℝ
  slope : ℝ
  atZero : fn 0 = base
  cert : HasDerivAt fn slope 0

namespace Curve
def const (a : ℝ) : Curve :=
  ⟨fun _ => a,a,0,rfl,hasDerivAt_const _ _⟩
def time : Curve := ⟨id,0,1,rfl,hasDerivAt_id _⟩
def add (a b : Curve) : Curve :=
  ⟨a.fn + b.fn, a.base+b.base, a.slope+b.slope,
    by simp only [Pi.add_apply,a.atZero,b.atZero],a.cert.add b.cert⟩
def sub (a b : Curve) : Curve :=
  ⟨a.fn - b.fn, a.base-b.base, a.slope-b.slope,
    by simp only [Pi.sub_apply,a.atZero,b.atZero],a.cert.sub b.cert⟩
def mul (a b : Curve) : Curve :=
  ⟨a.fn * b.fn, a.base*b.base, a.slope*b.base+a.base*b.slope,
    by simp only [Pi.mul_apply,a.atZero,b.atZero],by simpa only [a.atZero,b.atZero] using a.cert.mul b.cert⟩
def recip (a : Curve) (h : a.base ≠ 0) : Curve :=
  ⟨a.fn⁻¹, a.base⁻¹,-a.slope/a.base^2,
    by simp only [Pi.inv_apply,a.atZero],by simpa only [a.atZero] using a.cert.inv (a.atZero ▸ h)⟩
instance : Add Curve := ⟨add⟩
instance : Sub Curve := ⟨sub⟩
instance : Mul Curve := ⟨mul⟩
end Curve
theorem dslope_add (a b : Curve) : (a+b).slope = a.slope+b.slope := rfl
theorem dslope_sub (a b : Curve) : (a-b).slope = a.slope-b.slope := rfl
theorem dslope_mul (a b : Curve) : (a*b).slope = a.slope*b.base+a.base*b.slope := rfl
theorem dbase_add (a b : Curve) : (a+b).base = a.base+b.base := rfl
theorem dbase_sub (a b : Curve) : (a-b).base = a.base-b.base := rfl
theorem dbase_mul (a b : Curve) : (a*b).base = a.base*b.base := rfl


/-- At a fixed angular point of the graph r=t b, these are the restrictions
of metric components and their coordinate first partials. The higher-order
behavior is arbitrary, even for components with a vanishing first jet. -/
structure Along (m : MetricJet) (b : ℝ) where
  metric : Nat → Nat → ℝ → ℝ
  metric_zero : ∀ i j, metric i j 0 = g i j
  metric_deriv : ∀ i j, HasDerivAt (metric i j) (b * dg m 1 i j) 0
  coordD : Nat → Nat → Nat → ℝ → ℝ
  partial_zero : ∀ p i j, coordD p i j 0 = dg m p i j
  partial_deriv : ∀ p i j, HasDerivAt (coordD p i j) (b * ddg m 1 p i j) 0

def metricC {m b} (a : Along m b) (i j : Nat) : Curve :=
  ⟨a.metric i j,g i j,b*dg m 1 i j,a.metric_zero i j,a.metric_deriv i j⟩
def partialC {m b} (a : Along m b) (p i j : Nat) : Curve :=
  ⟨a.coordD p i j,dg m p i j,b*ddg m 1 p i j,a.partial_zero p i j,a.partial_deriv p i j⟩

def gammaC {m b} (a : Along m b) (n i j : Nat) : Curve :=
  Curve.const (1/2) * (partialC a i n j + partialC a j n i - partialC a n i j)

def detC {m b} (a : Along m b) : Curve :=
  metricC a 2 2 * metricC a 3 3 - metricC a 2 3 * metricC a 2 3

def invC {m b} (a : Along m b) (i j : Nat) : Curve :=
  let co := if i = 2 ∧ j = 2 then metricC a 3 3
            else if i = 3 ∧ j = 3 then metricC a 2 2
            else Curve.const 0 - metricC a 2 3
  co * (detC a).recip (by change (1:ℝ)*1-0*0 ≠ 0; norm_num)

/-- Angular gradient and Hessian of the speed in the center normal chart. -/
structure Speed where
  b : ℝ
  x : ℝ
  y : ℝ
  xx : ℝ
  xy : ℝ
  yy : ℝ

def grad (s : Speed) (i : Nat) := if i = 2 then s.x else s.y
def hess (s : Speed) (i j : Nat) :=
  if i = j then (if i = 2 then s.xx else s.yy) else s.xy

def tangentR (s : Speed) (i : Nat) := Curve.time * Curve.const (grad s i)

/-- k^v=1 fixes the scale. Orthogonality solves for k^A, and the null
quadratic solves for k^r. Here W_A=g_vA and q is the angular block. -/
def normalA {m} (s : Speed) (a : Along m s.b) (i : Nat) : Curve :=
  Curve.const 0 - (invC a i 2 * (metricC a 0 2 + tangentR s 2) +
                   invC a i 3 * (metricC a 0 3 + tangentR s 3))
def normalR {m} (s : Speed) (a : Along m s.b) : Curve :=
  Curve.const (-(1/2)) * (metricC a 0 0 +
    (metricC a 0 2 - tangentR s 2) * normalA s a 2 +
    (metricC a 0 3 - tangentR s 3) * normalA s a 3)

def normalGamma {m} (s : Speed) (a : Along m s.b) (i j : Nat) : Curve :=
  gammaC a 0 i j + normalR s a * gammaC a 1 i j +
  normalA s a 2 * gammaC a 2 i j + normalA s a 3 * gammaC a 3 i j

/-- g(k, ∇_{e_i}e_j), including the graph Hessian. Γ_{nrr}=0 in Gaussian
null gauge and g(k,∂r)=1. The outgoing second form is its negative. -/
def cutAcceleration {m} (s : Speed) (a : Along m s.b) (i j : Nat) : Curve :=
  Curve.time * Curve.const (hess s i j) + normalGamma s a i j +
  tangentR s i * normalGamma s a 1 j + tangentR s j * normalGamma s a i 1

def expansion {m} (s : Speed) (a : Along m s.b) : Curve :=
  Curve.const 0 - (invC a 2 2 * cutAcceleration s a 2 2 +
    invC a 2 3 * cutAcceleration s a 2 3 +
    invC a 3 2 * cutAcceleration s a 3 2 +
    invC a 3 3 * cutAcceleration s a 3 3)

theorem metric_first_variation (m : MetricJet) (s : Speed) (a : Along m s.b) :
    HasDerivAt (expansion s a).fn
      (-s.xx - s.yy + 2*(omega m 2 * s.x + omega m 3 * s.y) + s.b*radialCoefficient m) 0 := by
  convert (expansion s a).cert using 1
  simp only [expansion,cutAcceleration,normalGamma,normalR,normalA,invC,detC,
    tangentR,gammaC,metricC,partialC,grad,hess,radialCoefficient,omega,lowerGamma,
    divOmega,radialTrace,dslope_add,dslope_sub,dslope_mul,dbase_add,dbase_sub,dbase_mul,
    Curve.recip,Curve.const,Curve.time]
  norm_num [dg,ddg,g,Nat.min_def,Nat.max_def,dbase_sub,dslope_sub]
  ring

/-- Null cross-focusing at a MOTS. The source of the left side is the metric
trace of the outgoing form of the deformed graph. -/
theorem outward_null_first_variation (m : MetricJet) (s : Speed) (a : Along m s.b)
    (h : outgoingTrace m = 0) :
    HasDerivAt (expansion s a).fn
      (-s.xx - s.yy + 2*(omega m 2 * s.x + omega m 3 * s.y) +
       (gauss m + divOmega m - omega m 2 ^ 2 - omega m 3 ^ 2 - einsteinKL m)*s.b) 0 := by
  have e := metric_first_variation m s a
  rw [contracted_curvature,h,zero_mul,sub_zero,mul_comm s.b] at e
  exact e

theorem shear_independence (m n : MetricJet) (s : Speed) (a : Along m s.b)
    (b : Along n s.b) (hm : outgoingTrace m = 0) (hn : outgoingTrace n = 0)
    (hK : gauss m = gauss n) (hD : divOmega m = divOmega n)
    (hx : omega m 2 = omega n 2) (hy : omega m 3 = omega n 3)
    (hG : einsteinKL m = einsteinKL n) :
    deriv (expansion s a).fn 0 = deriv (expansion s b).fn 0 := by
  rw [(outward_null_first_variation m s a hm).deriv,
    (outward_null_first_variation n s b hn).deriv,hK,hD,hx,hy,hG]

/-- Metric check of the cut normal, including both orthogonality equations.
For H=[[a,c],[c,d]], W=(u,v), and cut slopes (p,q), the chosen
normal has time component 1, angular components (X,Y) and radial component Z. -/
theorem graph_null_normal (a c d u v p q vv : ℝ) (h : a*d-c^2 ≠ 0) :
    let X := -(d*(u+p)-c*(v+q))/(a*d-c^2)
    let Y := -(-c*(u+p)+a*(v+q))/(a*d-c^2)
    let Z := -(vv+(u-p)*X+(v-q)*Y)/2
    u+p+a*X+c*Y = 0 ∧ v+q+c*X+d*Y = 0 ∧
    vv+2*Z+2*u*X+2*v*Y+a*X^2+2*c*X*Y+d*Y^2 = 0 := by
  dsimp only
  generalize ht : a*d-c^2 = D at *
  and_intros <;> field_simp [h] <;> rw [← ht] <;> ring

abbrev Point := Fin 4 → ℝ
abbrev CoordinateMetric := Nat → Nat → Point → ℝ
def line (p : Point) (i : Nat) (z : ℝ) : Point := fun j => p j + if i = (j : Nat) then z else 0
def origin : Point := fun _ => 0
def partialAt (F : Point → ℝ) (i : Nat) (p : Point) : ℝ :=
  deriv (fun z => F (line p i z)) 0

/-- Chart assumptions only concern metric values and its first two coordinate
derivatives. No curvature, expansion or first variation is an input. -/
structure ChartAt (G : CoordinateMetric) (m : MetricJet) : Prop where
  symmetric : ∀ p i j, G i j p = G j i p
  radialGauge : ∀ p i, G 1 i p = if i = 0 then 1 else 0
  nullSheet : ∀ p, p 1 = 0 → ∀ i, i ≠ 1 → G 0 i p = 0
  value : ∀ i j, G i j origin = g i j
  first : ∀ p i j, HasDerivAt (fun z => G i j (line origin p z)) (dg m p i j) 0
  second : ∀ p i j, HasDerivAt (fun z => partialAt (G i j) p (line origin 1 z))
    (ddg m 1 p i j) 0
  angularSecond : ∀ p q i j, partialAt (partialAt (G i j) q) p origin = ddg m p q i j

private theorem line_zero (p : Point) (i : Nat) : line p i 0 = p := by
  funext j; simp [line]

def alongChart {G m} (C : ChartAt G m) (b : ℝ) : Along m b where
  metric i j := fun t => G i j (line origin 1 (t*b))
  metric_zero i j := by simp [line_zero,C.value]
  metric_deriv i j := by
    simpa only [Function.comp_def,id_eq,zero_mul,one_mul,mul_one,mul_comm] using
      ((C.first 1 i j).comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).mul_const b) (by simp))
  coordD p i j := fun t => partialAt (G i j) p (line origin 1 (t*b))
  partial_zero p i j := by simp only [zero_mul,line_zero,partialAt]; exact (C.first p i j).deriv
  partial_deriv p i j := by
    simpa only [Function.comp_def,id_eq,zero_mul,one_mul,mul_one,mul_comm] using
      ((C.second p i j).comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).mul_const b) (by simp))

theorem chart_outward_null_first_variation (G : CoordinateMetric) (m : MetricJet)
    (C : ChartAt G m) (s : Speed) (h : outgoingTrace m = 0) :
    HasDerivAt (expansion s (alongChart C s.b)).fn
      (-s.xx - s.yy + 2*(omega m 2 * s.x + omega m 3 * s.y) +
       (gauss m + divOmega m - omega m 2 ^ 2 - omega m 3 ^ 2 - einsteinKL m)*s.b) 0 :=
  outward_null_first_variation m s _ h

/-- Replace the outgoing covariant form by B+[[u,v],[v,-u]]. One free mixed
second derivative is adjusted to keep the normal Einstein contraction fixed. -/
def changeShear (m : MetricJet) (u v : ℝ) : MetricJet where
  first p i j := m.first p i j + if p ≠ 0 then 0 else
    if i = 2 ∧ j = 2 then 2*u else if i = 2 ∧ j = 3 then 2*v else
    if i = 3 ∧ j = 3 then -(2*u) else 0
  second p q i j := m.second p q i j + if p = 0 ∧ q = 1 ∧ i = 2 ∧ j = 2 then
    2*u*(m.first 1 2 2 - m.first 1 3 3) + 4*v*m.first 1 2 3 else 0

theorem change_shear_preserves_cross (m : MetricJet) (u v : ℝ) :
    let n := changeShear m u v
    outgoingTrace n = outgoingTrace m ∧ einsteinKL n = einsteinKL m ∧
    gauss n = gauss m ∧ divOmega n = divOmega m ∧
    omega n 2 = omega m 2 ∧ omega n 3 = omega m 3 ∧
    dg n 0 2 2/2 = dg m 0 2 2/2+u ∧ dg n 0 2 3/2 = dg m 0 2 3/2+v ∧
    dg n 0 3 3/2 = dg m 0 3 3/2-u := by
  dsimp [outgoingTrace,einsteinKL,ricci,riemann,swapNull,gauss,divOmega,omega,
    lowerGamma,ddg,dg,changeShear]
  norm_num [Nat.min_def,Nat.max_def]
  and_intros <;> ring

def dLowerGamma (m : MetricJet) (p a i j : Nat) :=
  (ddg m p i a j + ddg m p j a i - ddg m p a i j)/2

/-- Lower the derivative-of-Christoffels definition of curvature. The dg
terms differentiate the lowering metric in ∂_k(g_ia Γ^a_lj). -/
def curvatureFromConnection (m : MetricJet) (i j k l : Nat) :=
  dLowerGamma m k i l j - dLowerGamma m l i k j +
  let term a :=
    (lowerGamma m i k a - dg m k i a) * lowerGamma m (swapNull a) l j -
    (lowerGamma m i l a - dg m l i a) * lowerGamma m (swapNull a) k j
  term 0 + term 1 + term 2 + term 3

theorem einstein_from_christoffels (m : MetricJet) :
    let R := curvatureFromConnection m
    let Ric := fun i j => R 0 i 1 j + R 1 i 0 j + R 2 i 2 j + R 3 i 3 j
    einsteinKL m = -Ric 0 1 + (Ric 0 1 + Ric 1 0 + Ric 2 2 + Ric 3 3)/2 := by
  dsimp [einsteinKL,ricci,riemann,curvatureFromConnection,dLowerGamma,lowerGamma,
    swapNull,ddg,dg]
  norm_num [Nat.min_def,Nat.max_def]
  ring

theorem corner_expansion (m : MetricJet) (s : Speed) (a : Along m s.b) :
    (expansion s a).fn 0 = outgoingTrace m := by
  rw [(expansion s a).atZero]
  simp only [expansion,cutAcceleration,normalGamma,normalR,normalA,invC,detC,
    tangentR,gammaC,metricC,partialC,dbase_add,dbase_sub,dbase_mul,
    Curve.recip,Curve.const,Curve.time,outgoingTrace]
  norm_num [dg,g,Nat.min_def,Nat.max_def,dbase_sub]
  ring

theorem same_variation_after_shear_change (m : MetricJet) (u v : ℝ) (s : Speed)
    (a : Along m s.b) (b : Along (changeShear m u v) s.b) (h : outgoingTrace m = 0) :
    deriv (expansion s b).fn 0 = deriv (expansion s a).fn 0 := by
  obtain ⟨ht,hg,hk,hd,hx,hy,_⟩ := change_shear_preserves_cross m u v
  exact shear_independence _ _ s b a (ht.trans h) h hk hd hx hy hg

end KerrNewmanAdSMOTS.NullVariation
