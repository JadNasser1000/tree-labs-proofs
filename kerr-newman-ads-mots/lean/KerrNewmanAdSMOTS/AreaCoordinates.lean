module
public import KerrNewmanAdSMOTS.Reduction
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Canonical sphere coordinates on the open cylinder. The unit-area-scale
metric has diagonal entries 1/f and f, with all coefficients independent
of the angular variable. All calculations below are on f > 0. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.AreaCoordinates

inductive Axis where | x | angle deriving DecidableEq

open Axis

def metric (f : ℝ) : Axis → Axis → ℝ
  | x,x => 1/f | angle,angle => f | _,_ => 0

def inverseDiagonal (f : ℝ) : Axis → ℝ
  | x => f | angle => 1/f

/-- Coordinate derivatives of the diagonal metric. -/
def metricD (f df : ℝ) : Axis → Axis → Axis → ℝ
  | x,x,x => -df/f^2 | x,angle,angle => df | _,_,_ => 0

theorem metric_derivative {f : ℝ → ℝ} {u df : ℝ} (hf : f u ≠ 0)
    (hd : HasDerivAt f df u) (i j : Axis) :
    HasDerivAt (fun t => metric (f t) i j) (metricD (f u) df x i j) u := by
  cases i <;> cases j
  · simpa only [metric, metricD, one_div, Pi.inv_def] using hd.inv hf
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hd

/-- Levi-Civita formula, using diagonality of the inverse metric. -/
def christoffel (f df : ℝ) (i j k : Axis) :=
  inverseDiagonal f i * (metricD f df j i k + metricD f df k i j - metricD f df i j k)/2

theorem angle_connection_derivative {f df : ℝ → ℝ} {u ddf : ℝ}
    (h : HasDerivAt f (df u) u) (h' : HasDerivAt df ddf u) :
    HasDerivAt (fun t => christoffel (f t) (df t) x angle angle)
      (-(df u ^ 2 + f u * ddf)/2) u := by
  convert (h.mul h').neg.div_const 2 using 1 <;> simp [christoffel, inverseDiagonal, metricD, pow_two]

/-- Riemann contraction R^x_{angle x angle}/g_{angle angle}. -/
def gauss (f df ddΓ : ℝ) :=
  (ddΓ + christoffel f df x x x * christoffel f df x angle angle -
    christoffel f df x angle angle * christoffel f df angle x angle) / f

theorem curvature {f df : ℝ → ℝ} {u ddf : ℝ} (hf : f u ≠ 0)
    (h : HasDerivAt f (df u) u) (h' : HasDerivAt df ddf u) :
    gauss (f u) (df u) (deriv (fun t => christoffel (f t) (df t) x angle angle) u)
      = -ddf/2 := by
  rw [(angle_connection_derivative h h').deriv]
  unfold gauss christoffel
  simp [inverseDiagonal, metricD]
  field_simp
  ring

/-- The trace of the covariant Hessian for an axisymmetric scalar field. -/
def laplace (f df ds dds : ℝ) :=
  inverseDiagonal f x * (dds - christoffel f df x x x * ds) +
  inverseDiagonal f angle * (-christoffel f df x angle angle * ds)

theorem laplace_eq (f df ds dds : ℝ) (hf : f ≠ 0) :
    laplace f df ds dds = df*ds + f*dds := by
  simp [laplace, christoffel, metricD, inverseDiagonal]
  field_simp
  ring

/-- covector components (a,f b); divergence computed in the coordinate basis. -/
def normSq (f a b : ℝ) := inverseDiagonal f x*a^2 + inverseDiagonal f angle*(f*b)^2
def divergence (f df a da : ℝ) :=
  df*a + f*da + (christoffel f df x x x + christoffel f df angle angle x)*(f*a)

theorem normSq_eq (f a b : ℝ) (hf : f ≠ 0) : normSq f a b = f*a^2 + f*b^2 := by
  simp [normSq, inverseDiagonal]
  field_simp

theorem divergence_eq (f df a da : ℝ) (hf : f ≠ 0) :
    divergence f df a da = df*a + f*da := by
  dsimp [divergence, christoffel, inverseDiagonal, metricD]
  field_simp
  ring

/-- Assemble the intrinsic coordinate terms of the past-null first variation.
The Einstein contraction is supplied in terms of normal electromagnetic fields and matter. -/
theorem intrinsic_operator (D : ReducedData) (s ds dds : ℝ → ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    -laplace (D.f u) (D.f' u) (ds u) (dds u) +
      2*inverseDiagonal (D.f u) x*D.ωx u*ds u +
      (gauss (D.f u) (D.f' u)
        (deriv (fun t => christoffel (D.f t) (D.f' t) x angle angle) u)
      - normSq (D.f u) (D.ωx u) (D.w u) +
        divergence (D.f u) (D.f' u) (D.ωx u) (D.ωx' u) -
        (-D.μ + (D.ψE' u)^2 + (D.ψB' u)^2 + D.S u))*s u = D.redOp s ds dds u := by
  have hf := (D.hf_pos u hu).ne'
  have hc : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  rw [laplace_eq _ _ _ _ hf, curvature hf (D.hf_deriv u hc) (D.hf'_deriv u hc),
      normSq_eq _ _ _ hf, divergence_eq _ _ _ _ hf]
  dsimp [inverseDiagonal, ReducedData.redOp, ReducedData.potential]
  ring

end KerrNewmanAdSMOTS.AreaCoordinates
