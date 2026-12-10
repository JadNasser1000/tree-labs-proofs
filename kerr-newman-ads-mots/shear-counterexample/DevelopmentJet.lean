import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Normal evolution at a point of the Cauchy hypersurface. Use Gaussian
proper time and an orthonormal spatial normal coordinate frame at the point.
The sign convention is K = (∂ₜg)/2. Spatial indices run over three values. -/
noncomputable section
namespace Treelabs.Development
abbrev I := Fin 3
abbrev Mat := I → I → ℝ
inductive Dir | time | space (a : I)
open Dir
def sum3 (f : I → ℝ) := f 0 + f 1 + f 2
def δ (i j : I) : ℝ := if i=j then 1 else 0

structure SliceJet where
  second : Mat
  spatialDerivative : I → Mat
  spatialHessian : I → I → Mat

def K (s : SliceJet) (a b : I) := s.second (min a b) (max a b)
def dK (s : SliceJet) (p a b : I) := s.spatialDerivative p (min a b) (max a b)
def hh (s : SliceJet) (p q a b : I) :=
  s.spatialHessian (min p q) (max p q) (min a b) (max a b)
private theorem ksym (s : SliceJet) (a b : I) : K s a b = K s b a := by
  simp only [K,min_comm a b,max_comm a b]
private theorem dsym (s : SliceJet) (p a b : I) : dK s p a b = dK s p b a := by
  simp only [dK,min_comm a b,max_comm a b]
private theorem hsym₁ (s : SliceJet) (p q a b : I) : hh s p q a b = hh s q p a b := by
  simp only [hh,min_comm p q,max_comm p q]
private theorem hsym₂ (s : SliceJet) (p q a b : I) : hh s p q a b = hh s p q b a := by
  simp only [hh,min_comm a b,max_comm a b]

def first (s : SliceJet) : Dir → Dir → Dir → ℝ
  | time,space i,space j => 2*K s i j
  | _,_,_ => 0

/-- q is the prospective time derivative of K. -/
def second (s : SliceJet) (q : Mat) : Dir → Dir → Dir → Dir → ℝ
  | time,time,space i,space j => 2*q i j
  | time,space a,space i,space j | space a,time,space i,space j => 2*dK s a i j
  | space a,space b,space i,space j => hh s a b i j
  | _,_,_,_ => 0

def lower (s : SliceJet) (a b c : Dir) := (first s b a c + first s c a b - first s a b c)/2
def dLower (s : SliceJet) (q : Mat) (p a b c : Dir) :=
  (second s q p b a c + second s q p c a b - second s q p a b c)/2

/-- Derivative of the raised connection includes the derivative of the
inverse metric. The contraction has one negative and three positive signs. -/
def curvature (s : SliceJet) (q : Mat) (i j k l : Dir) :=
  dLower s q k i l j - dLower s q l i k j +
  let term a := (lower s i k a-first s k i a)*lower s a l j -
    (lower s i l a-first s l i a)*lower s a k j
  (-term time + sum3 (fun a => term (space a)))

def ricci (s : SliceJet) (q : Mat) (i j : Dir) :=
  -(curvature s q time i time j) + sum3 fun a => curvature s q (space a) i (space a) j

def spatialPlane (s : SliceJet) (a i b j : I) :=
  (hh s i b a j + hh s a j i b - hh s i j a b - hh s a b i j)/2
def spatialRic (s : SliceJet) (i j : I) := sum3 fun a => spatialPlane s a i a j
def H (s : SliceJet) := sum3 fun i => K s i i
def square (s : SliceJet) (i j : I) := sum3 fun a => K s a i*K s a j
def tr (a : Mat) := sum3 fun i => a i i
def momentum (s : SliceJet) (i : I) := sum3 fun a => dK s a a i - dK s i a a

theorem gaussian_ricci_components (s : SliceJet) (q : Mat) (qs : ∀ a b, q a b = q b a) (i j : I) :
    ricci s q (space i) (space j) = spatialRic s i j + q i j + H s*K s i j - 2*square s i j ∧
    ricci s q time (space i) = momentum s i ∧
    ricci s q time time = -tr q + tr (square s) := by
  simp only [ricci,curvature,dLower,lower,first,second,spatialRic,spatialPlane,H,square,tr,momentum,sum3]
  simp only [ksym,dsym,hsym₁,hsym₂,qs]
  constructor
  · ring
  constructor <;> ring

def norm2 (V : I → ℝ) := sum3 fun a => V a^2
def spatialStress (E B : I → ℝ) (i j : I) :=
  (norm2 E + norm2 B)*δ i j - 2*(E i*E j+B i*B j)

/-- The explicit Gaussian-time velocity of the second form. -/
def evolveK (s : SliceJet) (Λ : ℝ) (E B : I → ℝ) (i j : I) :=
  -spatialRic s i j - H s * K s i j + 2*square s i j + Λ*δ i j + spatialStress E B i j

theorem velocity_symmetric (s : SliceJet) (Λ : ℝ) (E B : I → ℝ) (i j : I) :
    evolveK s Λ E B i j = evolveK s Λ E B j i := by
  simp only [evolveK,spatialRic,spatialPlane,sum3,H,square,spatialStress,ksym,hsym₁,hsym₂,δ]
  by_cases e : i=j
  · subst j; rfl
  · simp [e,Ne.symm e]; ring

/-- If the spatial Hamiltonian constraint and source-free momentum projection
hold (parallel initial electric and magnetic fields), the computed velocity
satisfies every independent trace-reversed Einstein equation on the initial
slice, including the normal-normal equation. -/
theorem einstein_initial_evolution (s : SliceJet) (Λ : ℝ) (E B : I → ℝ)
    (ham : tr (spatialRic s) + (H s)^2 - tr (square s) = 2*Λ+2*(norm2 E+norm2 B))
    (mom : ∀ i, momentum s i = 0) (i j : I) :
    let q := evolveK s Λ E B
    ricci s q (space i) (space j) = Λ*δ i j + spatialStress E B i j ∧
    ricci s q time (space i) = 0 ∧ ricci s q time time = -Λ+norm2 E+norm2 B := by
  dsimp only
  obtain ⟨hs,hm,ht⟩ := gaussian_ricci_components s (evolveK s Λ E B) (velocity_symmetric s Λ E B) i j
  refine ⟨?_,hm.trans (mom i),?_⟩
  · rw [hs]; unfold evolveK; ring
  · rw [ht]
    simp only [tr,sum3] at ham ⊢
    simp only [evolveK,H,spatialStress,norm2,δ,sum3,ite_true] at ham ⊢
    linear_combination ham
/-- Frame orientation chosen so F(k,ℓ)=E and (*F)(k,ℓ)=B, with the first
spatial vector n and k=(t+n)/√2, ℓ=(t−n)/√2. -/
def parallelF (E B : ℝ) : Dir → Dir → ℝ
  | time,space i => if i=0 then -E else 0
  | space i,time => if i=0 then E else 0
  | space i,space j => if i=1 ∧ j=2 then B else if i=2 ∧ j=1 then -B else 0
  | time,time => 0

def minkowski : Dir → Dir → ℝ
  | time,time => -1
  | space a,space b => δ a b
  | _,_ => 0

def contractF (F : Dir → Dir → ℝ) (i j : Dir) :=
  -(F i time * F j time) + sum3 (fun a => F i (space a) * F j (space a))
def maxwellSource (F : Dir → Dir → ℝ) (i j : Dir) :=
  2*contractF F i j - minkowski i j*
    (-contractF F time time + sum3 (fun a => contractF F (space a) (space a)))/2

def alongNormal (c : ℝ) (i : I) := if i=0 then c else 0

theorem parallel_field_source (E B : ℝ) (i j : I) :
    maxwellSource (parallelF E B) (space i) (space j) =
      spatialStress (alongNormal E) (alongNormal B) i j ∧
    maxwellSource (parallelF E B) time (space i) = 0 ∧
    maxwellSource (parallelF E B) time time = E^2+B^2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [maxwellSource,contractF,spatialStress,parallelF,alongNormal,minkowski,δ,norm2,sum3] <;>
    (first | apply And.intro <;> ring | ring)

theorem normal_data_einstein_jet (s : SliceJet) (Λ E B : ℝ)
    (ham : tr (spatialRic s) + (H s)^2 - tr (square s) = 2*Λ+2*(E^2+B^2))
    (mom : ∀ i, momentum s i = 0) (i j : I) :
    let q := evolveK s Λ (alongNormal E) (alongNormal B)
    let source := fun u v => Λ*minkowski u v + maxwellSource (parallelF E B) u v
    ricci s q (space i) (space j) = source (space i) (space j) ∧
    ricci s q time (space i) = source time (space i) ∧ ricci s q time time = source time time := by
  have n (e : ℝ) : norm2 (alongNormal e) = e^2 := by norm_num [norm2,alongNormal,sum3]
  obtain ⟨h₁,h₂,h₃⟩ := einstein_initial_evolution s Λ (alongNormal E) (alongNormal B)
    (by simpa only [n] using ham) mom i j
  obtain ⟨p₁,p₂,p₃⟩ := parallel_field_source E B i j
  dsimp only
  rw [p₁,p₂,p₃,h₁,h₂,h₃,n,n]
  simp [minkowski]
  ring

/-- Maxwell's spatial magnetic two-form and the contravariant electric flux
density are the evolution variables. The two source-free divergence equations
are ∂_μ(sqrt(|g|) F^{μν})=0 and dF=0. P denotes the spatial-spatial block
of sqrt(|g|) F^{μν}. The arrays contain spatial derivatives at a slice point. -/
structure MaxwellSpatialJet where
  electricDensity : I → I → ℝ
  magneticForm : I → I → I → ℝ
  temporalForm : I → I → ℝ
  spatialDensity : I → I → I → ℝ

def maxwellNormal (m : MaxwellSpatialJet) :=
  (fun i => -sum3 fun a => m.spatialDensity a a i,
   fun i j => m.temporalForm i j - m.temporalForm j i)

def magneticConstraint (m : MaxwellSpatialJet) :=
  m.magneticForm 0 1 2 + m.magneticForm 1 2 0 + m.magneticForm 2 0 1
def electricConstraint (m : MaxwellSpatialJet) := sum3 fun i => m.electricDensity i i

/-- Every independent component of both Maxwell equations holds in the
resulting first jet when the two spatial Gauss constraints hold. -/
theorem maxwell_initial_evolution (m : MaxwellSpatialJet)
    (hB : magneticConstraint m = 0) (hE : electricConstraint m = 0) (i j : I) :
    let q := maxwellNormal m
    q.1 i + sum3 (fun a => m.spatialDensity a a i) = 0 ∧
    q.2 i j - m.temporalForm i j + m.temporalForm j i = 0 ∧
    m.magneticForm 0 1 2 + m.magneticForm 1 2 0 + m.magneticForm 2 0 1 = 0 ∧
    -(sum3 fun a => m.electricDensity a a) = 0 := by
  exact ⟨neg_add_cancel _,by dsimp [maxwellNormal]; ring,hB,neg_eq_zero.mpr hE⟩
end Treelabs.Development
