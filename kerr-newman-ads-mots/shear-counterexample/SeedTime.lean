import EinsteinEvolution
import JointAnalytic
import RealPDE
import Ingoing

noncomputable section
namespace Treelabs.SeedTime
open Treelabs.SeedCharts Treelabs.Cauchy Treelabs.CollarProgram Treelabs.Nagumo Metric
set_option maxHeartbeats 2000000
abbrev X := Treelabs.TimeChart.Point
abbrev State := Treelabs.EvolutionProgram.Slot
def angularMap : X →L[ℂ] Point := ContinuousLinearMap.pi fun i : Fin 2 =>
  (ContinuousLinearMap.proj i.succ : X →L[ℂ] ℂ)
def cylinderMap : X →L[ℂ] Cylinder := (ContinuousLinearMap.proj 0 : X →L[ℂ] ℂ).prod angularMap
def slice (north : Bool) (y : I → ℝ) (i : Slot) (x : X) :=
  canonical (prescribed north y) (seedCorner north y) (x 0) i (angularMap x)

/-- The collar fields are jointly analytic in all three spatial variables
of the subsequent Cauchy problem. -/
theorem joint_collar (north : Bool) (y : I → ℝ) (i : Slot) :
    AnalyticAt ℂ (slice north y i) 0 := by
  let d := prescribed north y
  let ini := seedCorner north y
  let V := series profileCoeff (rhs d) ini
  obtain ⟨hd,hi⟩ := prescribed_data_analytic north y
  obtain ⟨R,hR,K,hK,h1,hI,hF,_⟩ := input_cylinder d id ini hi (prescribed_rhs_analytic _ hd)
  obtain ⟨M,hM,L,hL,_,hV⟩ := formal_collar_bound d profileCoeff ini R K (1/R)
    h1 hK (by positivity) hI hF
  let r := R/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrr : 2*r ≤ R := by dsimp [r]; linarith
  let ρ := min r (r/(2*L))
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have angular_le (x : X) : ‖angularMap x‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun k => norm_le_pi_norm x k.succ
  let f (n : Nat) (x : X) := x 0^n*V n i (angularMap x)
  have ha (n : Nat) : AnalyticOnNhd ℂ (f n) (ball 0 ρ) := by
    intro x hx
    have hh : ‖x‖ < ρ := by simpa using hx
    have hz : ‖angularMap x‖ < R := by have h := (angular_le x).trans_lt (hh.trans_le (min_le_left ..)); linarith
    exact (((ContinuousLinearMap.proj 0 : X →L[ℂ] ℂ).analyticAt x).pow n).mul
      (((hV n i).1 _ (by simpa using hz)).comp (angularMap.analyticAt x))
  have bound (n : Nat) (x : X) (hx : ‖x‖ < ρ) : ‖f n x‖ ≤ M*(1/2:ℝ)^n := by
    have hz := (angular_le x).trans (hx.le.trans (min_le_left ..))
    have hval : ‖V n i (angularMap x)‖ ≤ M*(L/r)^n := by
      simpa using interior_estimate hr hrr hL.le hM.le (by decide : 0 ≤ 1) (hV n i) _ hz
    have ht := (norm_le_pi_norm x 0).trans_lt (hx.trans_le (min_le_right r (r/(2*L))))
    have ht' : ‖x 0‖*(L/r) ≤ 1/2 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp ht
      field_simp; linarith
    calc
      _ ≤ ‖x 0‖^n*(M*(L/r)^n) := by simpa [f,norm_mul,norm_pow] using mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ ‖x 0‖^n)
      _ = M*(‖x 0‖*(L/r))^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht' _) hM.le
  exact Treelabs.JointAnalytic.analytic_sum hρ f (fun n => M*(1/2)^n) (fun n => by positivity)
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left M) ha bound

/-- Split the s index from the two angular ones in Gaussian distance gauge. -/
def block (ss : ℂ) (w : I → ℂ) (T : Tensor) : Fin 3 → Fin 3 → ℂ :=
  Fin.cases (Fin.cases ss w) (fun i => Fin.cases (w i) (T i))
def metric2 (north : Bool) (y : I → ℝ) (x : X) (i j : I) :=
  slice north y .z x * (prescribed north y).metric i j (cylinderMap x)
def inv2 (north : Bool) (y : I → ℝ) (x : X) (i j : I) :=
  slice north y .v x * (prescribed north y).inv i j (cylinderMap x)
def tangentK (north : Bool) (y : I → ℝ) (x : X) (i j : I) :=
  let T := fun a b => (prescribed north y).tangential a b (cylinderMap x)
  T i j + (slice north y .tau x - tr2 (fun a => tr2 (fun b => inv2 north y x a b*T b a)))/2 *
    metric2 north y x i j
def g (north : Bool) (y : I → ℝ) (x : X) := block 1 (fun _ => 0) (metric2 north y x)
def vol (north : Bool) (y : I → ℝ) (x : X) :=
  slice north y .z x * (4/((b (shift y (angularMap x)))^2))
def areaSign (north : Bool) : ℂ := if north then -1 else 1
def initial (north : Bool) (y : I → ℝ) : State → X → ℂ
  | .metric i j => fun x => g north y x i j
  | .inv i j => fun x => block 1 (fun _ => 0) (inv2 north y x) i j
  | .second i j => fun x => block 0 (fun a => slice north y (.w a) x) (tangentK north y x) i j
  | .spatial a i j => Treelabs.TimeChart.D a (fun x => g north y x i j)
  | .volume => vol north y
  | .invVolume => fun x => (vol north y x)⁻¹
  | .electric i => fun x => if i=0 then vol north y x*slice north y .e x else 0
  | .magnetic i j => fun x =>
      let B := areaSign north*vol north y x*slice north y .b x
      if i=1 ∧ j=2 then B else if i=2 ∧ j=1 then -B else 0

private theorem analytic_block (ss : X → ℂ) (w : X → I → ℂ) (T : X → Tensor)
    (hs : AnalyticAt ℂ ss 0) (hw : ∀ a, AnalyticAt ℂ (fun x => w x a) 0)
    (ht : ∀ a b, AnalyticAt ℂ (fun x => T x a b) 0) (i j : Fin 3) :
    AnalyticAt ℂ (fun x => block (ss x) (w x) (T x) i j) 0 := by
  refine Fin.cases ?_ (fun a => ?_) i
  · exact Fin.cases hs (fun b => hw b) j
  · exact Fin.cases (hw a) (fun b => ht a b) j

theorem initial_analytic (north : Bool) (y : I → ℝ) (i : State) :
    AnalyticAt ℂ (initial north y i) 0 := by
  let d := prescribed north y
  obtain ⟨hd,_⟩ := prescribed_data_analytic north y
  obtain ⟨hm,hi,_,_,_,hT⟩ := hd
  have transport (F : JField) (hF : AnalyticAt ℂ F 0) :
      AnalyticAt ℂ (fun x : X => F (cylinderMap x)) 0 :=
    (show AnalyticAt ℂ F (cylinderMap 0) by simpa using hF).comp (cylinderMap.analyticAt _)
  have hg (a b) : AnalyticAt ℂ (fun x => metric2 north y x a b) 0 :=
    (joint_collar north y .z).mul (transport _ (hm a b))
  have hj (a b) : AnalyticAt ℂ (fun x => inv2 north y x a b) 0 :=
    (joint_collar north y .v).mul (transport _ (hi a b))
  have hK (a b) : AnalyticAt ℂ (fun x => tangentK north y x a b) 0 := by
    have hTF (i j) := transport _ (hT i j)
    have row (i : I) := ((hj i 0).mul (hTF 0 i)).add ((hj i 1).mul (hTF 1 i))
    exact (hTF a b).add ((((joint_collar north y .tau).sub ((row 0).add (row 1))).div
      analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).mul (hg a b))
  have hg3 (i j) : AnalyticAt ℂ (fun x => g north y x i j) 0 :=
    analytic_block _ _ _ analyticAt_const (fun _ => analyticAt_const) hg i j
  have hpos : b (shift y (angularMap 0)) ≠ 0 := by simpa [shift] using (center_data y)
  have hvol : AnalyticAt ℂ (vol north y) 0 := by
    have hB : AnalyticAt ℂ (fun x : X => b (shift y (angularMap x))) 0 := by
      have hZ (a : I) : AnalyticAt ℂ (fun x : X => shift y (angularMap x) a) 0 :=
        ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt _).comp
          (analyticAt_const.add (angularMap.analyticAt 0))
      exact analyticAt_const.add (((hZ 0).pow 2).add ((hZ 1).pow 2))
    have con (c : ℂ) : AnalyticAt ℂ (fun _ : X => c) 0 := analyticAt_const
    have hden := hB.pow 2
    have hden0 : b (shift y (angularMap 0))^2 ≠ 0 := pow_ne_zero _ hpos
    exact (joint_collar north y .z).mul ((con 4).div hden hden0)
  have h0 : slice north y .z 0 = 1 := by
    have hh (d : Background) (v : Slot → Field) (z : Point) (i : Slot) :
        canonical d v 0 i z = v i z := by simp [canonical,total,zero_pow_eq,series,formal]
    exact hh _ (seedCorner north y) _ .z
  have hne : vol north y 0 ≠ 0 := by
    unfold vol; rw [h0,one_mul]; exact div_ne_zero (by norm_num) (pow_ne_zero _ hpos)
  cases i with
  | metric i j => exact hg3 i j
  | inv i j => exact analytic_block _ _ _ analyticAt_const (fun _ => analyticAt_const) hj i j
  | second i j => exact analytic_block _ _ _ analyticAt_const (fun a => joint_collar north y (.w a)) hK i j
  | spatial a i j => exact ((ContinuousLinearMap.apply ℂ ℂ (Treelabs.TimeChart.axis a)).analyticAt _).comp (hg3 i j).fderiv
  | volume => exact hvol
  | invVolume => exact hvol.inv hne
  | electric i =>
    simp only [initial]; split_ifs
    · exact hvol.mul (joint_collar north y .e)
    · exact analyticAt_const
  | magnetic i j =>
    simp only [initial]; split_ifs
    · exact (analyticAt_const.mul hvol).mul (joint_collar north y .b)
    · exact ((analyticAt_const.mul hvol).mul (joint_collar north y .b)).neg
    · exact analyticAt_const

theorem seed_reduced_development (north : Bool) (y : I → ℝ) :
    let ini := initial north y
    let P := Treelabs.EinsteinEvolution.rhs (-3)
    ∃ r > 0, ∃ ε > 0, ∃ u : ℂ → State → X → ℂ,
      (u = fun t i => Treelabs.TimeEvolution.total (fun n =>
        Treelabs.TimeEvolution.series Treelabs.EinsteinEvolution.numbers P ini n i) t) ∧
      (∀ i z, ‖z‖ < r → u 0 i z = ini i z) ∧
      ∀ t, ‖t‖ < ε → ∀ i z, ‖z‖ < r →
        HasDerivAt (fun s => u s i z) (Treelabs.EinsteinEvolution.evaluate (u t) (P i) z) t :=
  Treelabs.EinsteinEvolution.reduced_time_development (-3) _ (initial_analytic north y)
end Treelabs.SeedTime
