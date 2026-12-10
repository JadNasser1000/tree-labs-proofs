import TimeSolve
import DevelopmentJet

/-! Gaussian proper time, unit lapse, zero shift and K = ∂ₜg/2. The
spatial derivatives of g are stored as independent components. Electric
variables are the flux densities sqrt(det g) F^{0i}, and magnetic variables
are the covariant spatial entries F_ij. All sums range over three spatial
indices. -/
noncomputable section
namespace Treelabs.EinsteinEvolution
open Treelabs.TimeChart Treelabs.TimeEvolution Treelabs.EvolutionProgram
set_option maxHeartbeats 2200000

private abbrev A := {p : Expr // order p=0}
private abbrev J := {p : Expr // order p ≤ 1}
private def num (n : ℝ) : A := ⟨.known n,rfl⟩
private def slot (s : Slot) : A := ⟨.var s,rfl⟩
private def sum (f : Axis → A) : A :=
  ⟨(f 0).1+(f 1).1+(f 2).1,by change max (max _ _) _ = 0; simp [(f 0).2,(f 1).2,(f 2).2]⟩
private def plus (a b : A) : A := ⟨a.1+b.1,by change max _ _ = 0; simp [a.2,b.2]⟩
private def times (a b : A) : A := ⟨a.1*b.1,by change _+_ = 0; rw [a.2,b.2]⟩
private def neg (a : A) : A := ⟨-a.1,a.2⟩
private def minus (a b : A) := plus a (neg b)
private def liftA (a : A) : J := ⟨a.1,a.2.le.trans (by decide : 0 ≤ 1)⟩
private def d (i : Axis) (a : A) : J := ⟨.dx i a.1,by change order a.1 + 1 ≤ 1; rw [a.2]⟩
private def addJ (a b : J) : J := ⟨a.1+b.1,max_le a.2 b.2⟩
private def negJ (a : J) : J := ⟨-a.1,a.2⟩
private def subJ (a b : J) := addJ a (negJ b)
private def sumJ (f : Axis → J) := addJ (addJ (f 0) (f 1)) (f 2)
private instance : Add A := ⟨plus⟩
private instance : Sub A := ⟨minus⟩
private instance : Mul A := ⟨times⟩
private def g (i j : Axis) := slot (.metric i j)
private def inv (i j : Axis) := slot (.inv i j)
private def k (i j : Axis) := slot (.second i j)
private def p (a i j : Axis) := slot (.spatial a i j)
private def f (i j : Axis) := slot (.magnetic i j)
private def e (i : Axis) := slot (.electric i)
private def vol := slot .volume
private def ivol := slot .invVolume
private def tr (T : Axis → Axis → A) := sum fun i => sum fun j => inv i j * T i j
private def Γ (a i j : Axis) := num (1/2) * sum (fun b =>
  inv a b * (p i b j + p j b i - p b i j))
private def ric (i j : Axis) := sumJ fun a => addJ
  (subJ (d a (Γ a i j)) (d j (Γ a i a)))
  (liftA (sum fun b => Γ a a b * Γ b i j - Γ a j b * Γ b i a))
private def f0 (i : Axis) := neg (ivol * sum (fun a => g i a * e a))
private def raised (i j : Axis) := vol * sum (fun a => sum fun b => inv i a * inv j b * f a b)
private def maxwellPair (i j : Axis) := neg (f0 i * f0 j) +
  sum (fun a => sum fun b => inv a b * f i a * f j b)
private def maxwellTrace := tr maxwellPair - tr (fun a b => f0 a * f0 b)
private def stress (i j : Axis) := num 2 * maxwellPair i j - num (1/2) * g i j * maxwellTrace

private def equation (Λ : ℝ) : Slot → J
  | .metric i j => liftA (num 2 * k i j)
  | .inv i j => liftA (num (-2) * sum (fun a => sum fun b => inv i a * k a b * inv b j))
  | .spatial a i j => d a (num 2 * k i j)
  | .second a b =>
    -- Evolve each independent component once in the symmetric spatial block.
    let i := min a b
    let j := max a b
    subJ (liftA (neg (tr k * k i j) +
      num 2 * sum (fun c => sum fun d => k i c * inv c d * k d j) +
      num Λ * g i j + stress i j)) (ric i j)
  | .volume => liftA (tr k * vol)
  | .invVolume => liftA (neg (tr k * ivol))
  | .electric i => negJ (sumJ fun a => d a (raised a i))
  | .magnetic i j => subJ (d i (f0 j)) (d j (f0 i))

def rhs (Λ : ℝ) (i : Slot) := (equation Λ i).1
theorem first_order (Λ : ℝ) (i : Slot) : order (rhs Λ i) ≤ 1 := (equation Λ i).2

theorem second_equation_symmetric (Λ : ℝ) (a b : Axis) :
    rhs Λ (.second a b) = rhs Λ (.second b a) := by
  simp only [rhs,equation,min_comm a b,max_comm a b]

def numbers (c : ℝ) (n : Nat) : Field := fun _ => if n=0 then (c:ℂ) else 0
private def size : Expr → ℝ
  | .known c => |c|
  | .var _ => 0
  | .neg p | .dx _ p => size p
  | .add p q | .mul p q => max (size p) (size q)

private theorem input_bound (P : Expr) (R K : ℝ) (hK : 0 ≤ K) (hp : size P ≤ K) :
    Raw numbers R K 1 P := by
  induction P with
  | known c =>
    intro n
    refine ⟨fun z _ => analyticAt_const,?_⟩
    intro z _
    cases n with
    | zero => simpa [numbers,size] using hp
    | succ n => simpa [numbers] using hK
  | var => trivial
  | neg p ih | dx _ p ih => exact ih hp
  | add p q ip iq | mul p q ip iq =>
    exact ⟨ip ((le_max_left ..).trans hp),iq ((le_max_right ..).trans hp)⟩

def evaluate (u : Slot → Field) : Expr → Field
  | .known c => fun _ => c
  | .var i => u i
  | .neg p => -evaluate u p
  | .mul p q => evaluate u p * evaluate u q
  | .add p q => evaluate u p + evaluate u q
  | .dx i p => D i (evaluate u p)

private theorem sum_numbers (c : ℝ) (t : ℂ) : total (numbers c) t = fun _ => (c:ℂ) := by
  funext z; simp [total,numbers,mul_ite]
private theorem actual_rhs (u : Slot → Field) (t : ℂ) (P : Expr) :
    value numbers u t P = evaluate u P := by
  induction P with
  | known c => exact sum_numbers c t
  | var i => rfl
  | neg p ih => exact congrArg Neg.neg ih
  | add p q ip iq => exact congrArg₂ (·+·) ip iq
  | mul p q ip iq => exact congrArg₂ (·*·) ip iq
  | dx a p ih => exact congrArg (D a) ih

theorem analytic_inputs (Λ : ℝ) (ini : Slot → Field)
    (hi : ∀ i, AnalyticAt ℂ (ini i) 0) :
    ∃ r > 0, ∃ M ≥ 0, r ≤ 1 ∧
      (∀ i, Hol r (ini i) ∧ Bound r 0 M (ini i)) ∧
      ∀ i, Raw numbers r M 1 (rhs Λ i) := by
  classical
  let M := ∑ i : Slot, (‖ini i 0‖+1+|size (rhs Λ i)|)
  have pos (i : Slot) : 0 ≤ ‖ini i 0‖+1+|size (rhs Λ i)| := by positivity
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => pos i)
  have leM (i : Slot) : ‖ini i 0‖+1+|size (rhs Λ i)| ≤ M :=
    Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)
  have hloc (i : Slot) : ∀ᶠ z in nhds (0:Point),
      AnalyticAt ℂ (ini i) z ∧ ‖ini i z‖ < ‖ini i 0‖+1 :=
    (hi i).eventually_analyticAt.and ((hi i).continuousAt.norm.eventually_lt
      (continuousAt_const (y := ‖ini i 0‖+1)) (by linarith))
  have hall := Filter.eventually_all.mpr hloc
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hall
  let r := min R 1
  have hrr : 0 < r := lt_min hR zero_lt_one
  have hInit (i) : Hol r (ini i) ∧ Bound r 0 M (ini i) := by
    have allz (z : Point) (hz : ‖z‖ < r) := hr (show z ∈ Metric.ball 0 R by simpa using hz.trans_le (min_le_left ..)) i
    exact ⟨fun z hz => (allz z (by simpa using hz)).1,fun z hz => by
      have h := (allz z hz).2
      simp only [pow_zero,mul_one]
      linarith [leM i,abs_nonneg (size (rhs Λ i))]⟩
  have known (i) := input_bound (rhs Λ i) r M hM (by
    linarith [leM i,le_abs_self (size (rhs Λ i)),norm_nonneg (ini i 0)])
  exact ⟨r,hrr,M,hM,min_le_right ..,hInit,known⟩

/-- A genuine time interval of solutions of the reduced Gaussian-time
evolution equations. Data need only be analytic germs at the spatial center.
Gauge and constraints are separate from this reduced-system theorem. -/
theorem reduced_time_development (Λ : ℝ) (ini : Slot → Field)
    (hi : ∀ i, AnalyticAt ℂ (ini i) 0) :
    ∃ r > 0, ∃ ε > 0, ∃ u : ℂ → Slot → Field,
      (u = fun t i => total (fun n => series numbers (rhs Λ) ini n i) t) ∧
      (∀ i z, ‖z‖ < r → u 0 i z = ini i z) ∧
      ∀ t, ‖t‖ < ε → ∀ i z, ‖z‖ < r →
        HasDerivAt (fun s => u s i z) (evaluate (u t) (rhs Λ i) z) t := by
  obtain ⟨r,hrr,M,hM,hR,hInit,known⟩ := analytic_inputs Λ ini hi
  obtain ⟨ε,hε,u,hu,h0,hd⟩ := local_time_solution (rhs Λ) (first_order Λ) numbers ini
    r M 1 hrr hR hM zero_le_one hInit known
  refine ⟨r/2,by positivity,ε,hε,u,hu,h0,?_⟩
  intro t ht i z hz
  exact (hd t ht i z hz).congr_deriv (congrFun (actual_rhs (u t) t (rhs Λ i)) z)
end Treelabs.EinsteinEvolution
