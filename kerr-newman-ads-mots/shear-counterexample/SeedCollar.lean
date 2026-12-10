import SeedBackground

noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Nagumo Treelabs.Cauchy Treelabs.CollarProgram
set_option maxHeartbeats 2500000
def shift (y : I → ℝ) (z : Point) := embed y + z
def prescribed (north : Bool) (y : I → ℝ) := background
  (fun z => h (shift y z)) (fun z => freeVelocity north (shift y z))
  (fun z => extrinsic north (shift y z))
def seedCorner (north : Bool) (y : I → ℝ) : Slot → Field
  | .u | .p _ => fun _ => 0
  | .v | .z => fun _ => 1
  | .h => fun z => trace (prod2 (inverse (h (shift y z))) (areaSecond north (shift y z)))
  | .tau => fun z => trace (prod2 (inverse (h (shift y z))) (extrinsic north (shift y z)))
  | .w i => fun z => normalConnection north (shift y z) i
  | .e => fun z => electric north (shift y z)
  | .b => fun z => magnetic north (shift y z)

theorem prescribed_data_analytic (n : Bool) (y : I → ℝ) :
    AnalyticBackground (prescribed n y) 0 ∧ ∀ i, AnalyticAt ℂ (seedCorner n y i) 0 := by
  obtain ⟨hI,hS,hw,he,hb⟩ := seed_forms_analytic n y
  have hp : AnalyticAt ℂ (fun w : Point => ((0:ℂ),w)) (embed y) := analyticAt_const.prod analyticAt_id
  have hh (i j : I) : AnalyticAt ℂ (fun w => h w i j) (embed y) := (metric_analytic y i j).comp hp
  have hd : det (h (embed y)) ≠ 0 := by
    rw [regular_seed_determinant]; have hn := center_data y
    exact pow_ne_zero _ (div_ne_zero (by norm_num) (pow_ne_zero _ hn))
  have hi (i j : I) : AnalyticAt ℂ (fun w => inverse (h w) i j) (embed y) := by
    unfold inverse det; split_ifs <;> fun_prop (disch := exact hd)
  have hs : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have hA (i j : I) : AnalyticAt ℂ (fun w => areaSecond n w i j) (embed y) :=
    ((hS i j).sub (hI i j)).div analyticAt_const hs
  have hT (i j : I) : AnalyticAt ℂ (fun w => extrinsic n w i j) (embed y) :=
    ((hS i j).add (hI i j)).div analyticAt_const hs
  have hAm (i j : I) : AnalyticAt ℂ (fun w => prod2 (inverse (h w)) (areaSecond n w) i j) (embed y) :=
    ((hi i 0).mul (hA 0 j)).add ((hi i 1).mul (hA 1 j))
  have hTm (i j : I) : AnalyticAt ℂ (fun w => prod2 (inverse (h w)) (extrinsic n w) i j) (embed y) :=
    ((hi i 0).mul (hT 0 j)).add ((hi i 1).mul (hT 1 j))
  have hV (i j : I) : AnalyticAt ℂ (fun w => freeVelocity n w i j) (embed y) := by
    exact (hAm i j).sub ((((hAm 0 0).add (hAm 1 1)).div analyticAt_const (by norm_num)).mul analyticAt_const)
  have transport (f : Field) (hf : AnalyticAt ℂ f (embed y)) :
      AnalyticAt ℂ (fun z => f (shift y z)) 0 := by
    have hs' : AnalyticAt ℂ (shift y) 0 := by unfold shift; fun_prop
    apply AnalyticAt.comp (f := shift y) _ hs'
    simpa [shift] using hf
  constructor
  · apply background_analytic
    · intro i j; exact transport _ (hh i j)
    · intro i j; exact transport _ (hV i j)
    · intro i j; exact transport _ (hT i j)
    · simpa [shift] using hd
  · intro i
    cases i with
    | u | p | v | z => exact analyticAt_const
    | h => exact transport _ ((hAm 0 0).add (hAm 1 1))
    | tau => exact transport _ ((hTm 0 0).add (hTm 1 1))
    | w i => exact transport _ (hw i)
    | e => exact transport _ he
    | b => exact transport _ hb

def Valid (p : Expr) := ∀ f ∈ leaves p, AnalyticAt ℂ f 0
private theorem vconst (c : ℝ) : Valid (Expr.num c) := by
  intro f hf
  obtain rfl : f = fun _ => (c:ℂ) := Finset.mem_singleton.mp hf
  exact analyticAt_const
private theorem vfield (f : Series) : Valid (.known f) ↔ AnalyticAt ℂ f 0 := by simp [Valid,leaves]
private theorem vvar (i : Slot) : Valid (.var i) := by simp [Valid,leaves]
private theorem vneg (p : Expr) : Valid (-p) ↔ Valid p := Iff.rfl
private theorem vdx (i : Axis) (p : Expr) : Valid (.dx i p) ↔ Valid p := Iff.rfl
private theorem vadd (p q : Expr) : Valid (p+q) ↔ Valid p ∧ Valid q := by
  classical
  change (∀ f ∈ leaves p ∪ leaves q, _) ↔ _
  simp [Valid,Finset.mem_union,or_imp,forall_and]
private theorem vsub (p q : Expr) : Valid (p-q) ↔ Valid p ∧ Valid q := vadd p (-q)
private theorem vmul (p q : Expr) : Valid (p*q) ↔ Valid p ∧ Valid q := vadd p q
attribute [local simp] vconst vfield vvar vneg vdx vadd vsub vmul

theorem prescribed_rhs_analytic (d : Background) (h : AnalyticBackground d 0) (i : Slot) :
    Valid (rhs d i) := by
  obtain ⟨hm,hi,hc,hR,hV,hT⟩ := h
  have hr (a b) : Valid (System.raised ops (fields d) a b) := by simp [System.raised,ops,fields,hi]
  have hA (a b) : Valid (System.mixedA ops (fields d) a b) := by
    simp [System.mixedA,System.half,System.delta,ops,fields,hV]
  have hT' (a b) : Valid (System.mixedT ops (fields d) a b) := by
    simp [System.mixedT,System.baseT,System.sum2,System.half,System.delta,ops,fields,System.raised,hi,hT]
  have hg (k a b) : Valid (System.gamma ops (fields d) k a b) := by
    simp [System.gamma,System.sum2,System.delta,ops,fields,hc,hm,hi]
  simp only [ops,fields] at hr hA hT' hg
  cases i <;> simp [rhs,System.rhs,System.lapHat,System.divW,System.divT,System.wNorm,
    System.pairTrace,System.sum2,hA,hT',hg,hr,System.half,ops,fields,hR,hi,hc]

/-- Actual holomorphic normal evolution around every real point of either
regular seed chart. No coefficient-growth or analytic-background premise
remains. The right hand side takes derivatives of the solution itself. -/
theorem seed_chart_collar (north : Bool) (y : I → ℝ) :
    ∃ r > 0, ∃ ε > 0, ∃ u : ℂ → Slot → Field,
      (u = fun t i => total (fun n => series profileCoeff (rhs (prescribed north y)) (seedCorner north y) n i) t) ∧
      (∀ i z, ‖z‖ < r → u 0 i z = seedCorner north y i z) ∧
      ∀ t, ‖t‖ < ε → ∀ i z, ‖z‖ < r →
        HasDerivAt (fun w => u w i z) (lookup id (u t) t (rhs (prescribed north y) i) z) t := by
  obtain ⟨hd,hi⟩ := prescribed_data_analytic north y
  exact analytic_collar_germ _ id _ hi (prescribed_rhs_analytic _ hd)
end Treelabs.SeedCharts
