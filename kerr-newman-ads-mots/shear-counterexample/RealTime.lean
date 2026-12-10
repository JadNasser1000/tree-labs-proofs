import SeedTime
import TimeRegularity

noncomputable section
namespace Treelabs.RealTime
open Treelabs.SeedTime Treelabs.SeedCharts Treelabs.EvolutionProgram Treelabs.TimeEvolution
open Treelabs.Cauchy (Reflects reflects_derivative)
open Treelabs.EinsteinEvolution (evaluate rhs)
open Metric Filter
open scoped Topology
set_option maxHeartbeats 2000000
private theorem angular_star (x : X) : angularMap (star x) = star (angularMap x) := rfl
private theorem cylinder_star (x : X) : cylinderMap (star x) = star (cylinderMap x) := rfl

private theorem slice_real (n : Bool) (y : I → ℝ) (i : Treelabs.CollarProgram.Slot) :
    Reflects (slice n y i) := by
  obtain ⟨hbg,hi⟩ := real_seed_inputs n y
  intro x
  exact Treelabs.Cauchy.canonical_reflects _ _ hi (rhs_reflects _ hbg) (x 0) i (angularMap x)

private theorem block_real (c : ℂ) (hc : star c=c) (w : I → X → ℂ) (M : I → I → X → ℂ)
    (hw : ∀ i, Reflects (w i)) (hM : ∀ i j, Reflects (M i j)) (i j : Axis) :
    Reflects (fun x => block c (fun a => w a x) (fun a b => M a b x) i j) := by
  refine Fin.cases ?_ (fun a => ?_) i
  · exact Fin.cases (fun _ => hc.symm) (fun b => hw b) j
  · exact Fin.cases (hw a) (fun b => hM a b) j

theorem initial_real (n : Bool) (y : I → ℝ) (i : Slot) :
    Reflects (initial n y i) := by
  obtain ⟨⟨hm,hi,_,_,_,hT⟩,_⟩ := real_seed_inputs n y
  have fg (a b : I) : Reflects (fun x => metric2 n y x a b) := by
    intro x; simp only [metric2,slice_real,cylinder_star,hm a b,star_mul']
  have fj (a b : I) : Reflects (fun x => inv2 n y x a b) := by
    intro x; simp only [inv2,slice_real,cylinder_star,hi a b,star_mul']
  have fK (a b : I) : Reflects (fun x => tangentK n y x a b) := by
    intro x; simp only [tangentK,tr2,cylinder_star,slice_real,fj,fg,hT,star_mul',star_add,
      star_sub,star_div₀,star_ofNat]
  have fG (i j) : Reflects (fun x => g n y x i j) :=
    block_real 1 (star_one _) _ _ (fun _ _ => (star_zero _).symm) fg i j
  have fs (x : X) : shift y (angularMap (star x)) = star (shift y (angularMap x)) := by
    funext a; simp [shift,embed,Pi.star_apply,angularMap]
  have fvol : Reflects (vol n y) := by
    intro x
    simp [vol,slice_real,fs,b,t,star_div₀,star_mul',Pi.star_apply]
  cases i with
  | metric i j => exact fG i j
  | inv i j => exact block_real 1 (star_one _) _ _ (fun _ _ => (star_zero _).symm) fj i j
  | second i j => exact block_real 0 (star_zero _) _ _ (fun a => slice_real n y (.w a)) fK i j
  | spatial a i j => exact reflects_derivative _ _ (axis_fixed a) (fG i j)
  | volume => exact fvol
  | invVolume => intro x; simp [initial,fvol]
  | electric i => intro x; by_cases h : i=0 <;> simp [initial,h,fvol,slice_real,star_mul']
  | magnetic i j =>
    have hs : star (areaSign n) = areaSign n := by cases n <;> simp [areaSign]
    intro x; simp only [initial]; split_ifs <;> simp [fvol,slice_real,star_mul',hs]

abbrev Space := Axis → ℝ
def liftSpace : Space →L[ℝ] X :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
private theorem fixed (x : Space) : star (liftSpace x) = liftSpace x := by
  funext i; simp [liftSpace,Pi.star_apply]
def realField (f : X → ℂ) (x : Space) := (f (liftSpace x)).re
def dx (a : Axis) (f : Space → ℝ) (x : Space) := fderiv ℝ f x (Pi.single a 1)
theorem real_derivative (a : Axis) (f : X → ℂ) (x : Space)
    (h : DifferentiableAt ℂ f (liftSpace x)) :
    dx a (realField f) x = (Treelabs.TimeChart.D a f (liftSpace x)).re := by
  have hF := Complex.reCLM.hasFDerivAt.comp x
    ((h.hasFDerivAt.restrictScalars ℝ).comp x liftSpace.hasFDerivAt)
  have e : liftSpace (Pi.single a 1) = Treelabs.TimeChart.axis a := by
    funext i; by_cases h : i=a <;> simp [liftSpace,Treelabs.TimeChart.axis,h,Pi.single_eq_of_ne]
  change fderiv ℝ ((Complex.reCLM : ℂ → ℝ) ∘ f ∘ liftSpace) x _ = _
  rw [hF.fderiv]; change (fderiv ℂ f (liftSpace x) (liftSpace (Pi.single a 1))).re = _
  rw [e]; rfl

def realEvaluate (u : Slot → Space → ℝ) : Expr → Space → ℝ
  | .known c => fun _ => c
  | .var i => u i
  | .neg p => -realEvaluate u p
  | .add p q => realEvaluate u p + realEvaluate u q
  | .mul p q => realEvaluate u p * realEvaluate u q
  | .dx a p => dx a (realEvaluate u p)

private theorem expr_real (u : Slot → X → ℂ) (hu : ∀ i, Reflects (u i))
    (P : Expr) : Reflects (evaluate u P) := by
  induction P with
  | known c => intro x; simp [evaluate]
  | var i => exact hu i
  | neg p h => intro x; simpa [evaluate] using congrArg Neg.neg (h x)
  | add p q h k => intro x; simp [evaluate,h x,k x]
  | mul p q h k => intro x; simp [evaluate,h x,k x,star_mul']
  | dx a p h => exact reflects_derivative _ _ (axis_fixed a) h

private theorem expr_analytic (u : Slot → X → ℂ) (z : X)
    (hu : ∀ i, AnalyticAt ℂ (u i) z) (P : Expr) : AnalyticAt ℂ (evaluate u P) z := by
  induction P with
  | known => exact analyticAt_const
  | var i => exact hu i
  | neg p h => exact h.neg
  | add p q h k => exact h.add k
  | mul p q h k => exact h.mul k
  | dx a p h => exact ((ContinuousLinearMap.apply ℂ ℂ (Treelabs.TimeChart.axis a)).analyticAt _).comp h.fderiv

theorem restrict_equation (u : Slot → X → ℂ) (hu : ∀ i, Reflects (u i))
    (P : Expr) (x : Space) (ha : ∀ i, AnalyticAt ℂ (u i) (liftSpace x)) :
    realEvaluate (fun i => realField (u i)) P x = realField (evaluate u P) x := by
  induction P generalizing x with
  | known c => simp [realEvaluate,realField,evaluate]
  | var i => rfl
  | neg p h => exact congrArg Neg.neg (h x ha)
  | add p q h k => exact congrArg₂ (·+·) (h x ha) (k x ha)
  | mul p q h k =>
    have hh := expr_real u hu p (liftSpace x)
    rw [fixed] at hh
    exact (congrArg₂ (·*·) (h x ha) (k x ha)).trans
      (by simp [realField,evaluate,Complex.mul_re,Complex.conj_eq_iff_im.mp hh.symm])
  | dx a p h =>
    have hn : ∀ᶠ v in 𝓝 x, ∀ i, AnalyticAt ℂ (u i) (liftSpace v) :=
      Filter.eventually_all.mpr fun i => liftSpace.continuous.continuousAt ((ha i).eventually_analyticAt)
    have he : realEvaluate (fun i => realField (u i)) p =ᶠ[𝓝 x] realField (evaluate u p) :=
      hn.mono fun v hv => h v hv
    change (fderiv ℝ _ x) _ = _
    rw [he.fderiv_eq]
    exact real_derivative a _ x (expr_analytic u _ ha p).differentiableAt

/-- The actual prescribed seed evolves on a real open four-dimensional
coordinate ball. All three spatial differentiations in the reduced equations
are real Fréchet derivatives of the constructed real fields. -/
theorem real_seed_development (n : Bool) (y : I → ℝ) :
    let ini := initial n y
    let U := fun (t : ℝ) i x => (solution (-3) ini i ((t:ℂ),liftSpace x)).re
    ∃ ρ > 0, (∀ i x, ‖liftSpace x‖ < ρ → U 0 i x = realField (ini i) x) ∧
      ∀ t : ℝ, |t| < ρ → ∀ x, ‖liftSpace x‖ < ρ → ∀ i,
        (solution (-3) ini i ((t:ℂ),liftSpace x)).im = 0 ∧
        HasDerivAt (fun s => U s i x) (realEvaluate (U t) (rhs (-3) i) x) t := by
  let ini := initial n y
  let V := solution (-3) ini
  obtain ⟨r,hr,ε,hε,u,hu,h0,hD⟩ := seed_reduced_development n y
  subst u
  have han (i) := joint_time_analytic (-3) ini (initial_analytic n y) i
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.eventually_all.mpr (fun i => (han i).eventually_analyticAt))
  let ρ := min R (min r ε)
  have hρ : 0 < ρ := lt_min hR (lt_min hr hε)
  refine ⟨ρ,hρ,?_,?_⟩
  · intro i x hx
    exact congrArg Complex.re (h0 i (liftSpace x) (hx.trans_le ((min_le_right ..).trans (min_le_left ..))))
  intro t ht x hx i
  have hs (j) := solution_real (-3) ini (initial_real n y) j
  have hu (j) : Reflects (fun z => V j ((t:ℂ),z)) := by
    intro z
    exact (congrArg (V j) (show ((t:ℂ),star z) = star ((t:ℂ),z) from Prod.ext (by simp) rfl)).trans (hs j _)
  have hf := hu i (liftSpace x)
  rw [fixed] at hf
  refine ⟨Complex.conj_eq_iff_im.mp hf.symm,?_⟩
  have hz : ‖liftSpace x‖ < r := hx.trans_le ((min_le_right ..).trans (min_le_left ..))
  have he : ‖(t:ℂ)‖ < ε := by simpa using ht.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hd := (hD (t:ℂ) he i (liftSpace x) hz).real_of_complex
  have hpair : ((t:ℂ),liftSpace x) ∈ ball (0:ℂ×X) R := by
    simpa [Prod.norm_def] using (max_lt (ht.trans_le (min_le_left ..)) (hx.trans_le (min_le_left ..)))
  have hsp (j) : AnalyticAt ℂ (fun z => V j ((t:ℂ),z)) (liftSpace x) :=
    (hball hpair j).comp (f := fun z : X => ((t:ℂ),z)) (analyticAt_const.prod analyticAt_id)
  exact hd.congr_deriv (restrict_equation _ hu _ x hsp).symm
end Treelabs.RealTime
