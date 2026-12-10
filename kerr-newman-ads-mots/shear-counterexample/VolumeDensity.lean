import SpatialEinstein
import SeedSignature
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section
namespace Treelabs.VolumeDensity
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.SeedCharts Treelabs.SeedTime Treelabs.TimeEvolution
open Metric Filter
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 2400000

def derivativeMatrix (v : Event) (Q : Spatial) : Spatial := Matrix.of fun i j => d v (Q i j)
theorem jacobi (w : Event) (Q V : Spatial) (hi : Q*V=1) :
    d w Q.det = Q.det * (V*derivativeMatrix w Q).trace := by
  have adj : Q.adjugate = Q.det • V := by
    calc
      _ = Q.adjugate*(Q*V) := by rw [hi,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  have formal : d w Q.det = (Q.adjugate*derivativeMatrix w Q).trace := by
    simp [Matrix.det_fin_three,Matrix.adjugate_fin_three,Matrix.trace,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_three,
      derivativeMatrix,d_add,d_sub,d_mul]
    ring
  rw [formal,adj,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

private theorem angular_det (z : Treelabs.Nagumo.Point) (_hn : det (h z) ≠ 0) :
    det (h z) = (4/(b z^2))^2 := regular_seed_determinant z

def initialMetric (n : Bool) (y : I → ℝ) (x : X) : Matrix Axis Axis ℂ :=
  Matrix.of fun a b => initial n y (.metric a b) x
private theorem block_det (t : ℂ) (F : Tensor) :
    (Matrix.of (Treelabs.SeedTime.block 1 (fun _ => 0) (fun i j => t*F i j))).det = t^2*det F := by
  rw [Matrix.det_fin_three]
  change 1*(t*F 0 0)*(t*F 1 1)-1*(t*F 0 1)*(t*F 1 0)-0*0*(t*F 1 1)+
    0*(t*F 0 1)*0+0*0*(t*F 1 0)-0*(t*F 0 0)*0 = _
  unfold det; ring

private theorem slice_density (n : Bool) (y : I → ℝ) (x : X) (hn : (initialMetric n y x).det≠0) :
    (initialMetric n y x).det = (initial n y .volume x)^2 := by
  let H := fun z => h (shift y z)
  let D₀ := fun z => freeVelocity n (shift y z)
  let p := cylinderMap x
  let F := freeMetric H D₀ p
  let α := slice n y .z x
  have eqn : (initialMetric n y x).det=α^2*det F := block_det α F
  have nf : det F ≠ 0 := by intro he; apply hn; rw [eqn,he,mul_zero]
  have tr0 : trace (D₀ p.2)=0 := by
    let A₀ := prod2 (inverse (H p.2)) (areaSecond n (shift y p.2))
    change (A₀ 0 0-trace A₀/2*ident 0 0)+(A₀ 1 1-trace A₀/2*ident 1 1)=0
    simp [trace,ident]; ring
  have denom : 1+p.1^2*det (D₀ p.2) ≠ 0 := by
    intro he; apply nf
    have hz (i j : I) : F i j=0 := by simp only [F,freeMetric,he,div_zero]
    simp only [det,hz,mul_zero,sub_self]
  have detF := freeMetric_determinant H D₀ p tr0 denom
  have nH : det (h (shift y p.2)) ≠ 0 := by rw [← show det F = det (h (shift y p.2)) from detF]; exact nf
  rw [eqn,show det F=det (h (shift y p.2)) from detF,angular_det _ nH]
  change α^2*(4/(b (shift y (angularMap x))^2))^2 = (α*(4/(b (shift y (angularMap x))^2)))^2
  ring

theorem initial_density (n : Bool) (y : I → ℝ) :
    ∀ᶠ x : X in 𝓝 0, (initialMetric n y x).det = (initial n y .volume x)^2 := by
  filter_upwards [Treelabs.TimeGauge.initial_inverse n y] with x hx
  let Q := initialMetric n y x
  let V : Matrix Axis Axis ℂ := Matrix.of fun a b => initial n y (.inv a b) x
  have inv : Q*V=1 := by
    apply Matrix.ext; intro i j
    simpa only [Matrix.mul_apply,Fin.sum_univ_three,Q,V,initialMetric,Matrix.of_apply,Matrix.one_apply,
      Treelabs.TimeGauge.delta3,Treelabs.TimeGauge.prod3,Treelabs.MaxwellEvolution.tri] using hx i j
  have hi := congrArg Matrix.det inv
  rw [Matrix.det_mul,Matrix.det_one] at hi
  exact slice_density n y x (left_ne_zero_of_mul_eq_one hi)

private theorem state_trace (n : Bool) (y : I → ℝ) :
    let U := state n y
    let T := (V n y*K n y).trace
    d dt (U .volume) = T*U .volume ∧ d dt (U .invVolume) = -(T*U .invVolume) := by
  let U := state n y
  let Tr := Treelabs.MaxwellEvolution.tri (fun a => Treelabs.MaxwellEvolution.tri (fun b => U (.inv a b)*U (.second a b)))
  have h : Tr = (V n y*K n y).trace := by
    have hk := (metric_facts n y).2.1
    have s (a b) : U (.second b a)=U (.second a b) := congrArg (fun m : Spatial => m a b) hk
    change Tr = _
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_three,V,K,Matrix.of_apply,Tr,
      Treelabs.MaxwellEvolution.tri,U] at *
    rw [s 0 1,s 0 2,s 1 2]
  constructor
  · exact (evolution n y .volume).trans (congrArg (fun z => z*U .volume) h)
  · exact (evolution n y .invVolume).trans (congrArg (fun z => -(z*U .invVolume)) h)

private def pointMetric (n : Bool) (y : I → ℝ) (p : Event) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => solution (-3) (initial n y) (.metric i j) p
private theorem determinant_germ (n : Bool) (y : I → ℝ) :
    ∃ h : AnalyticAt ℂ (fun p => (pointMetric n y p).det) 0,
      ofFun (fun p => (pointMetric n y p).det) h = (G n y).det := by
  have ha (i j) := joint_time_analytic (-3) (initial n y) (initial_analytic n y) (.metric i j)
  have abstract (M : Axis → Axis → Scalar) (h : ∀ i j, AnalyticAt ℂ (M i j) 0) :
      AnalyticAt ℂ (fun p => (Matrix.of fun i j => M i j p).det) 0 := by
    simp only [Matrix.det_fin_three,Matrix.of_apply]
    have t (i j k l a b : Axis) := ((h i j).mul (h k l)).mul (h a b)
    exact (((((t 0 0 1 1 2 2).sub (t 0 0 1 2 2 1)).sub (t 0 1 1 0 2 2)).add
      (t 0 1 1 2 2 0)).add (t 0 2 1 0 2 1)).sub (t 0 2 1 1 2 0)
  have an := abstract _ ha
  refine ⟨an,?_⟩
  rw [Matrix.det_fin_three]
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun p => Matrix.det_fin_three (pointMetric n y p)

/-- The evolved density squared is precisely the determinant of the actual
spatial metric. This identifies the density used in Maxwell's equations. -/
theorem metric_density (n : Bool) (y : I → ℝ) :
    state n y .volume * state n y .volume = (G n y).det := by
  let U := state n y
  let M := G n y
  let v := V n y
  let K₀ := K n y
  obtain ⟨_,_,hi,_,_⟩ := metric_facts n y
  obtain ⟨hVol,hIv⟩ := state_trace n y
  have dm : derivativeMatrix dt M = (2:A) • K₀ := by
    apply Matrix.ext; intro i j; exact (derivatives n y 0 i j).2
  have dj : d dt M.det = M.det*((2:A)*(v*K₀).trace) := by
    rw [jacobi dt M v hi,dm,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  let f := fun p => (pointMetric n y p).det * solution (-3) (initial n y) .invVolume p *
    solution (-3) (initial n y) .invVolume p
  obtain ⟨an,eqn⟩ := determinant_germ n y
  have hv := joint_time_analytic (-3) (initial n y) (initial_analytic n y) .invVolume
  have hf : AnalyticAt ℂ f 0 := (an.mul hv).mul hv
  have fe : ofFun f hf = M.det * U .invVolume * U .invVolume := by
    rw [← show ofFun _ an = M.det from eqn]; rfl
  have dd : d dt (ofFun f hf) = 0 := by
    rw [fe,d_mul,d_mul,dj,show d dt (U .invVolume) = -((v*K₀).trace*U .invVolume) from hIv]; ring
  have zd : time f =ᶠ[𝓝 0] 0 := Germ.coe_eq.mp (congrArg Subtype.val dd)
  have fc := constant_time hf zd
  have pr : Tendsto (fun p : Event => p.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  have z0 := (solution_equations (-3) (initial n y) (initial_analytic n y)).1
  have hinit (x : X) : pointMetric n y (0,x)=initialMetric n y x :=
    Matrix.ext fun _ _ => z0 _ x
  have reci := Treelabs.TimeGauge.reciprocal_volume n y
  have pr₀ : Tendsto (fun p : Event => ((0:ℂ),p.2)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  have constF : ofFun f hf=1 := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    filter_upwards [fc,pr (initial_density n y),pr₀ reci] with p hp hx hr
    rw [hp]
    change (pointMetric n y (0,p.2)).det * solution (-3) _ .invVolume (0,p.2) * _ = 1
    rw [hinit,hx,z0]
    change solution (-3) _ .volume (0,p.2)*solution (-3) _ .invVolume (0,p.2) = 1 at hr
    rw [z0,z0] at hr
    linear_combination (initial n y .volume p.2 * initial n y .invVolume p.2+1)*hr
  have rv : U .volume*U .invVolume=1 := Subtype.ext (Germ.coe_eq.mpr reci)
  rw [fe] at constF
  calc
    _ = (M.det*U .invVolume*U .invVolume)*(U .volume*U .volume) := by rw [constF,one_mul]
    _ = M.det*(U .volume*U .invVolume)*(U .volume*U .invVolume) := by ring
    _ = _ := by rw [rv,mul_one,mul_one]
end Treelabs.VolumeDensity
