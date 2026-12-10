import ContractCurvature
import MetricSymmetry

noncomputable section
namespace Treelabs.SeedGeometry
open Treelabs.Directions Treelabs.EvolutionProgram Treelabs.TimeEvolution Treelabs.SeedTime
open Treelabs.SeedCharts Treelabs.AnalyticGerms Treelabs.Curvature Metric Filter
open scoped Topology Matrix
set_option maxHeartbeats 1800000
abbrev Full := Slot → Scalar
abbrev Spatial := Matrix Axis Axis A

def fieldEval (U : Full) : Expr → Scalar
  | .known c => fun _ => c
  | .var i => U i
  | .neg a => -fieldEval U a
  | .add a b => fieldEval U a + fieldEval U b
  | .mul a b => fieldEval U a * fieldEval U b
  | .dx a b => space a (fieldEval U b)

private theorem eval_analytic (U : Full) (p : Event) (hU : ∀ i, AnalyticAt ℂ (U i) p)
    (P : Expr) : AnalyticAt ℂ (fieldEval U P) p := by
  induction P with
  | known => exact analyticAt_const
  | var i => exact hU i
  | neg _ h => exact h.neg
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | dx a _ h => exact analytic_diff (sp a) h

private theorem eval_slice (U : Full) (P : Expr) (p : Event) (hU : ∀ i, AnalyticAt ℂ (U i) p) :
    fieldEval U P p = Treelabs.EinsteinEvolution.evaluate (fun i z => U i (p.1,z)) P p.2 := by
  induction P generalizing p with
  | known | var => rfl
  | neg _ h => exact congrArg Neg.neg (h p hU)
  | add _ _ h k => exact congrArg₂ (·+·) (h p hU) (k p hU)
  | mul _ _ h k => exact congrArg₂ (·*·) (h p hU) (k p hU)
  | dx a b h =>
    rw [fieldEval,space_line p a (eval_analytic U p hU b)]
    have hc : Tendsto (fun z : Treelabs.TimeChart.Point => (p.1,z)) (𝓝 p.2) (𝓝 p) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have allH := Filter.eventually_all.mpr fun i => (hU i).eventually_analyticAt
    have hh : (fun z => fieldEval U b (p.1,z)) =ᶠ[𝓝 p.2]
        Treelabs.EinsteinEvolution.evaluate (fun i z => U i (p.1,z)) b :=
      by filter_upwards [hc allH] with z hz; exact h (p.1,z) hz
    exact congrArg (fun L : X →L[ℂ] ℂ => L (Treelabs.TimeChart.axis a)) hh.fderiv_eq

def germEval (u : Slot → A) : Expr → A
  | .known c => scalar c
  | .var i => u i
  | .neg a => -germEval u a
  | .add a b => germEval u a + germEval u b
  | .mul a b => germEval u a * germEval u b
  | .dx a b => d (sp a) (germEval u b)

private theorem eval_germ (U : Full) (h : ∀ i, AnalyticAt ℂ (U i) 0) (P : Expr) :
    germEval (fun i => ofFun (U i) (h i)) P = ofFun (fieldEval U P) (eval_analytic _ _ h P) := by
  induction P with
  | known | var => rfl
  | neg p h => exact congrArg Neg.neg h
  | add _ _ h k => exact congrArg₂ (·+·) h k
  | mul _ _ h k => exact congrArg₂ (·*·) h k
  | dx a b h => exact congrArg (d (sp a)) h

def state (n : Bool) (y : I → ℝ) (i : Slot) : A :=
  ofFun (solution (-3) (initial n y) i) (joint_time_analytic (-3) _ (initial_analytic n y) i)

theorem evolution (n : Bool) (y : I → ℝ) (i : Slot) :
    d dt (state n y i) = germEval (state n y) (Treelabs.EinsteinEvolution.rhs (-3) i) := by
  let ini := initial n y
  let U := solution (-3) ini
  have h (i) := joint_time_analytic (-3) ini (initial_analytic n y) i
  have he := (solution_equations (-3) ini (initial_analytic n y)).2
  change d dt (ofFun (U i) (h i)) = germEval (fun k => ofFun (U k) (h k)) _
  rw [eval_germ,d_ofFun,eq_iff]
  filter_upwards [he] with p hp
  exact (hp.2 i).trans (eval_slice U _ p hp.1).symm

def G (n : Bool) (y : I → ℝ) : Spatial := Matrix.of fun i j => state n y (.metric i j)
def V (n : Bool) (y : I → ℝ) : Spatial := Matrix.of fun i j => state n y (.inv i j)
def K (n : Bool) (y : I → ℝ) : Spatial := Matrix.of fun i j => state n y (.second i j)

theorem metric_facts (n : Bool) (y : I → ℝ) :
    (G n y).transpose = G n y ∧ (K n y).transpose = K n y ∧
    G n y*V n y=1 ∧ (V n y).transpose = V n y ∧ V n y*G n y=1 := by
  let U := solution (-3) (initial n y)
  have h (i) := joint_time_analytic (-3) (initial n y) (initial_analytic n y) i
  have hs := Treelabs.MetricSymmetry.seed_symmetry n y
  have hG : (G n y).transpose=G n y := by
    apply Matrix.ext; intro i j; apply (eq_iff _ _ _ _).2
    exact hs.mono fun p hp => (hp j i).1
  have hK : (K n y).transpose=K n y := by
    apply Matrix.ext; intro i j; apply (eq_iff _ _ _ _).2
    exact hs.mono fun p hp => (hp j i).2
  have hInv := Treelabs.TimeGauge.seed_metric_inverse n y
  have hI : G n y*V n y=1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
    by_cases e : i=j <;> simp only [e,ite_true,ite_false] <;> apply Subtype.ext <;> apply Germ.coe_eq.mpr
    · filter_upwards [hInv] with p hp
      simpa only [Treelabs.TimeGauge.delta3,Treelabs.TimeGauge.prod3,Treelabs.MaxwellEvolution.tri,e,ite_true] using hp j j
    · filter_upwards [hInv] with p hp
      simpa only [Treelabs.TimeGauge.delta3,Treelabs.TimeGauge.prod3,Treelabs.MaxwellEvolution.tri,e,ite_false] using hp i j
  have hT := congrArg Matrix.transpose hI
  rw [Matrix.transpose_mul,hG,Matrix.transpose_one] at hT
  have hV : (V n y).transpose=V n y := by
    calc
      _ = (V n y).transpose*(G n y*V n y) := by rw [hI,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,hT,Matrix.one_mul]
  exact ⟨hG,hK,hI,hV,hV ▸ hT⟩

theorem derivatives (n : Bool) (y : I → ℝ) (a i j : Axis) :
    d (sp a) (G n y i j) = state n y (.spatial a i j) ∧
    d dt (G n y i j) = (2:A)*K n y i j := by
  constructor
  · apply Subtype.ext; apply Germ.coe_eq.mpr
    exact (Treelabs.TimeGauge.metric_jet n y a i j).symm
  · exact evolution n y (.metric i j)

/-- Block diagonal proper-time metric, with g₀₀ = -1 and vanishing shift. -/
def block (q : Spatial) : Tensor2 :=
  Matrix.of (Fin.cases (Fin.cases (-1) (fun _ => 0)) (fun i => Fin.cases 0 (q i)))
theorem block_inv (M N : Spatial) (h : M*N=1) : block M * block N = 1 := by
  have hh (i j) := congrArg (fun m : Spatial => m i j) h
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [block,Ne.symm (Fin.succ_ne_zero _)]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [block]
    · simpa [block,Matrix.one_apply,Matrix.mul_apply] using hh i j
theorem block_sym (M : Spatial) (h : M.transpose=M) : (block M).transpose = block M := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Fin.cases rfl (fun _ => rfl) j
  · exact Fin.cases rfl (fun j => congrArg (fun m : Spatial => m i j) h) j

/-- The contracted curvature identity for the actual seed development and its
true inverse. It holds on a neighborhood, as equality of analytic germs. -/
theorem seed_curvature_identity (n : Bool) (y : I → ℝ) (b : Index) :
    let g := block (G n y)
    let v := block (V n y)
    let T := cov4 (connection g v) (loweredR g (connection g v))
    2*(∑ r, ∑ z, ∑ u, ∑ a, v r z*v u a*T r u z a b) =
      ∑ u, ∑ a, ∑ z, ∑ r, v u a*v z r*T b u z a r := by
  obtain ⟨hG,_,hI,hV,_⟩ := metric_facts n y
  exact contracted_curvature _ _ (block_sym _ hG) (block_sym _ hV) (block_inv _ _ hI) b
end Treelabs.SeedGeometry
