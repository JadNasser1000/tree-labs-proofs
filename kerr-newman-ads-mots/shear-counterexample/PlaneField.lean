import TimeInitial
noncomputable section
namespace Treelabs.PlaneField
open Treelabs.SeedCharts Treelabs.SeedTime Treelabs.EvolutionProgram Treelabs.TimeEvolution
open Treelabs.EinsteinEvolution (numbers rhs)
open Treelabs.Cauchy (canonical)
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-! Each stereographic chart carries one Gaussian-time development on the
whole plane: the developments built around different centers are translates
of the development built around the center of the chart. -/

/-- The spatial coordinate offset of a chart center. -/
def off (y : I → ℝ) : X := Fin.cases 0 (fun a => (y a:ℂ))
theorem embed_zero : embed 0=0 := by funext a; simp [embed]
theorem radius_off (y : I → ℝ) (x : X) : (x+off y) 0=x 0 := by simp [off]
theorem angular_off (y : I → ℝ) (x : X) : angularMap (x+off y)=shift y (angularMap x) := by
  funext a; simp [angularMap,off,shift,embed,add_comm]
theorem shift_zero (z : Nagumo.Point) : shift 0 z=z := by simp [shift,embed_zero]
theorem slice_recenter (n : Bool) (y : I → ℝ) (i : CollarProgram.Slot) (x : X) :
    slice n y i x=slice n 0 i (x+off y) := by
  unfold slice; rw [chart_recenter,chart_recenter,radius_off,angular_off,shift_zero]
theorem free_recenter (n : Bool) (y : I → ℝ) (r : ℂ) (a : Nagumo.Point) :
    freeMetric (fun z => h (shift y z)) (fun z => freeVelocity n (shift y z)) (r,a)=
      freeMetric h (freeVelocity n) (r,shift y a) := by
  funext i j; simp only [freeMetric]
theorem bg_metric (n : Bool) (y : I → ℝ) (x : X) :
    (fun i j => (prescribed n y).metric i j (cylinderMap x))=
      freeMetric h (freeVelocity n) (x 0,shift y (angularMap x)) := free_recenter n y (x 0) (angularMap x)
theorem bg_metric_zero (n : Bool) (y : I → ℝ) (x : X) :
    (fun i j => (prescribed n 0).metric i j (cylinderMap (x+off y)))=
      freeMetric h (freeVelocity n) (x 0,shift y (angularMap x)) := by
  have e := bg_metric n 0 (x+off y)
  rw [radius_off,angular_off,shift_zero] at e; exact e
theorem bg_tangential (n : Bool) (y : I → ℝ) (x : X) (i j : I) :
    (prescribed n y).tangential i j (cylinderMap x)=(prescribed n 0).tangential i j (cylinderMap (x+off y)) := by
  change extrinsic n (shift y (angularMap x)) i j=extrinsic n (shift 0 (angularMap (x+off y))) i j
  rw [angular_off,shift_zero]
theorem metric2_recenter (n : Bool) (y : I → ℝ) (x : X) (i j : I) :
    metric2 n y x i j=metric2 n 0 (x+off y) i j := by
  unfold metric2
  rw [slice_recenter n y,congrFun (congrFun (bg_metric n y x) i) j,congrFun (congrFun (bg_metric_zero n y x) i) j]
theorem inv2_recenter (n : Bool) (y : I → ℝ) (x : X) (i j : I) :
    inv2 n y x i j=inv2 n 0 (x+off y) i j := by
  change slice n y .v x*inverse (fun i j => (prescribed n y).metric i j (cylinderMap x)) i j=
    slice n 0 .v (x+off y)*inverse (fun i j => (prescribed n 0).metric i j (cylinderMap (x+off y))) i j
  rw [slice_recenter n y,bg_metric,bg_metric_zero]
theorem tangentK_recenter (n : Bool) (y : I → ℝ) (x : X) (i j : I) :
    tangentK n y x i j=tangentK n 0 (x+off y) i j := by
  simp only [tangentK,metric2_recenter n y,inv2_recenter n y,slice_recenter n y,bg_tangential n y]
theorem g_recenter (n : Bool) (y : I → ℝ) (x : X) (i j : Axis) : g n y x i j=g n 0 (x+off y) i j := by
  unfold g
  rw [show metric2 n y x=metric2 n 0 (x+off y) from funext fun a => funext fun b => metric2_recenter n y x a b]
theorem vol_recenter (n : Bool) (y : I → ℝ) (x : X) : vol n y x=vol n 0 (x+off y) := by
  simp only [vol,slice_recenter n y,angular_off,shift_zero]
/-- The initial data of every centered chart are translates of one field. -/
theorem initial_recenter (n : Bool) (y : I → ℝ) (s : Slot) (x : X) :
    initial n y s x=initial n 0 s (x+off y) := by
  cases s with
  | metric i j => exact g_recenter n y x i j
  | inv i j =>
    change block 1 (fun _ => 0) (inv2 n y x) i j=block 1 (fun _ => 0) (inv2 n 0 (x+off y)) i j
    rw [show inv2 n y x=inv2 n 0 (x+off y) from funext fun a => funext fun b => inv2_recenter n y x a b]
  | second i j =>
    change block 0 (fun a => slice n y (.w a) x) (tangentK n y x) i j=
      block 0 (fun a => slice n 0 (.w a) (x+off y)) (tangentK n 0 (x+off y)) i j
    rw [show tangentK n y x=tangentK n 0 (x+off y) from funext fun a => funext fun b => tangentK_recenter n y x a b,
      show (fun a => slice n y (.w a) x)=fun a => slice n 0 (.w a) (x+off y) from
        funext fun a => slice_recenter n y _ x]
  | spatial a i j =>
    change fderiv ℂ (fun x => g n y x i j) x (TimeChart.axis a)=
      fderiv ℂ (fun x => g n 0 x i j) (x+off y) (TimeChart.axis a)
    rw [show (fun x => g n y x i j)=fun x => (fun x => g n 0 x i j) (x+off y) from
      funext fun x => g_recenter n y x i j]
    exact congrArg (fun L : X →L[ℂ] ℂ => L (TimeChart.axis a))
      (fderiv_comp_add_right (𝕜 := ℂ) (f := fun x => g n 0 x i j) (x := x) (off y))
  | volume => exact vol_recenter n y x
  | invVolume => change (vol n y x)⁻¹=(vol n 0 (x+off y))⁻¹; rw [vol_recenter]
  | electric i =>
    change (if i=0 then vol n y x*slice n y .e x else 0)=if i=0 then vol n 0 (x+off y)*slice n 0 .e (x+off y) else 0
    rw [vol_recenter,slice_recenter n y]
  | magnetic i j =>
    simp only [initial,vol_recenter n y,slice_recenter n y]

/-! ### Translation covariance of the Cauchy series in time -/
def mv (c : X) (f : TimeChart.Field) : TimeChart.Field := fun x => f (x+c)
theorem eval_translate (c : X) (V W : Coefficients) (p : Expr) (n : Nat)
    (h : ∀ k ≤ n, ∀ i, W k i=mv c (V k i)) :
    eval numbers W p n=mv c (eval numbers V p n) := by
  induction p generalizing n with
  | known f => rfl
  | var i => exact h n le_rfl i
  | neg p ih => exact congrArg Neg.neg (ih n h)
  | add p q ip iq => exact congrArg₂ (·+·) (ip n h) (iq n h)
  | dx a p ih =>
    funext z
    change fderiv ℂ (eval numbers W p n) z _=_
    rw [ih n h]
    exact congrArg (fun L : X →L[ℂ] ℂ => L (TimeChart.axis a))
      (fderiv_comp_add_right (𝕜 := ℂ) (f := eval numbers V p n) (x := z) c)
  | mul p q ip iq =>
    funext z
    change (∑ k ∈ Finset.range (n+1), _*_)=∑ k ∈ Finset.range (n+1), _*_
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [ip k (fun j hj => h j (hj.trans hk')),iq (n-k) (fun j hj => h j (hj.trans (Nat.sub_le ..)))]
    rfl
theorem series_translate (c : X) (P : Slot → Expr) (ini : Slot → TimeChart.Field) (n : Nat) (j : Slot) :
    series numbers P (fun j => mv c (ini j)) n j=mv c (series numbers P ini n j) := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [series_succ,series_succ]
      have h := eval_translate c (series numbers P ini) (series numbers P (fun j => mv c (ini j))) (P j) n
        (fun k hk i => ih k (Nat.lt_succ_of_le hk) i)
      funext x
      exact congrArg (fun v : TimeChart.Field => v x/((n:ℂ)+1)) h
theorem solution_translate (Λ : ℝ) (c : X) (ini : Slot → TimeChart.Field) (i : Slot) (p : ℂ × X) :
    solution Λ (fun j => mv c (ini j)) i p=solution Λ ini i (p.1,p.2+c) := by
  unfold solution total
  apply tsum_congr; intro n
  exact congrArg (fun f : TimeChart.Field => p.1^n*f p.2) (series_translate c (rhs Λ) ini n i)
/-- The development around any center is a translate of the development
around the chart origin, as an identity of functions. -/
theorem solution_recenter (n : Bool) (y : I → ℝ) (i : Slot) (p : ℂ × X) :
    solution (-3) (initial n y) i p=solution (-3) (initial n 0) i (p.1,p.2+off y) := by
  rw [show initial n y=fun j => mv (off y) (initial n 0 j) from
    funext fun j => funext fun x => initial_recenter n y j x]
  exact solution_translate (-3) (off y) (initial n 0) i p
end Treelabs.PlaneField
