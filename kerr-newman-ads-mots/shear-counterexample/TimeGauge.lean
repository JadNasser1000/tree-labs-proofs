import ConstraintUniqueness
import SeedGauss

noncomputable section
namespace Treelabs.TimeGauge
open Treelabs.Directions Treelabs.TimeChart Treelabs.EvolutionProgram Treelabs.TimeEvolution
open Treelabs.SeedTime Treelabs.SeedCharts Treelabs.MaxwellEvolution Metric Filter
open scoped Topology
set_option maxHeartbeats 2000000

theorem metric_jet (n : Bool) (y : I → ℝ) (a i j : Axis) :
    let U := solution (-3) (initial n y)
    U (.spatial a i j) =ᶠ[𝓝 0] space a (U (.metric i j)) := by
  let ini := initial n y
  let U := solution (-3) ini
  have hi := initial_analytic n y
  obtain ⟨init,eqn⟩ := solution_equations (-3) ini hi
  have ha (i) := joint_time_analytic (-3) ini hi i
  let G := U (.metric i j)
  let K := U (.second i j)
  let P := U (.spatial a i j)
  let vel : Scalar := fun p => ((2:ℝ):ℂ)*K p
  have hv (p) (h : AnalyticAt ℂ K p) : AnalyticAt ℂ vel p := analyticAt_const.mul h
  have hG : time G =ᶠ[𝓝 0] vel := by filter_upwards [eqn] with p hp; exact hp.2 (.metric i j)
  have hP : time P =ᶠ[𝓝 0] space a vel := by
    filter_upwards [eqn] with p hp
    exact (hp.2 (.spatial a i j)).trans (space_line p a (hv p (hp.1 _))).symm
  let err := P - space a G
  have hall (p) (h : ∀ i, AnalyticAt ℂ (U i) p) : AnalyticAt ℂ err p :=
    (h _).sub (analytic_diff (sp a) (h _))
  have zeros : time err =ᶠ[𝓝 0] 0 := by
    filter_upwards [eqn,hP,congr_diff (sp a) hG] with p hp h1 h2
    have he := ((hp.1 (.spatial a i j)).differentiableAt.hasFDerivAt.sub
      (analytic_diff (sp a) (hp.1 (.metric i j))).differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ err p dt = 0
    change fderiv ℂ err p = _ at he
    rw [he]
    change time P p - diff dt (diff (sp a) G) p = 0
    rw [mixed dt (sp a) (show AnalyticAt ℂ G p from hp.1 _)]
    exact sub_eq_zero.mpr (h1.trans h2.symm)
  have hc := constant_time (hall _ ha) zeros
  have hs : Tendsto (fun p : Event => ((0:ℂ),p.2)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  filter_upwards [hc,hs eqn] with p hp hh
  apply sub_eq_zero.mp
  change err p = 0
  rw [hp]
  change P (0,p.2) - space a G (0,p.2) = 0
  rw [space_line (0,p.2) a (show AnalyticAt ℂ G (0,p.2) from hh.1 _)]
  have eg : (fun z => G (0,z)) = ini (.metric i j) := funext (init _)
  rw [eg]; exact sub_eq_zero.mpr (init _ _)

theorem reciprocal_volume (n : Bool) (y : I → ℝ) :
    let U := solution (-3) (initial n y)
    U .volume * U .invVolume =ᶠ[𝓝 0] 1 := by
  let ini := initial n y
  let U := solution (-3) ini
  have hi := initial_analytic n y
  obtain ⟨init,eqn⟩ := solution_equations (-3) ini hi
  have ha (i) := joint_time_analytic (-3) ini hi i
  have zeros : time (U .volume * U .invVolume) =ᶠ[𝓝 0] 0 := by
    filter_upwards [eqn] with p hp
    have hh := ((hp.1 .volume).differentiableAt.hasFDerivAt.mul (hp.1 .invVolume).differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (U .volume * U .invVolume) p dt = 0
    rw [hh]
    let H := tri fun i => tri fun j => U (.inv i j) p * U (.second i j) p
    have h1 : time (U .volume) p = H*U .volume p := hp.2 _
    have h2 : time (U .invVolume) p = -(H*U .invVolume p) := hp.2 _
    change U .volume p * time (U .invVolume) p + U .invVolume p * time (U .volume) p = 0
    rw [h1,h2]; ring
  have hc := constant_time ((ha .volume).mul (ha .invVolume)) zeros
  have hne : ini .volume 0 ≠ 0 := by
    have h0 (d : Treelabs.CollarProgram.Background) (v : Treelabs.CollarProgram.Slot → Treelabs.Nagumo.Field)
        (z : Treelabs.Nagumo.Point) (i : Treelabs.CollarProgram.Slot) :
        Treelabs.Cauchy.canonical d v 0 i z = v i z := by
      simp [Treelabs.Cauchy.canonical,Treelabs.Cauchy.total,zero_pow_eq,Treelabs.Cauchy.series,Treelabs.Cauchy.formal]
    have hZ : slice n y .z 0 = 1 := h0 _ (seedCorner n y) _ .z
    change slice n y .z 0 * _ ≠ 0
    rw [hZ,one_mul]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ (by simpa [shift] using (center_data y)))
  have pr : Tendsto (fun p : Event => p.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [hc,pr ((hi .volume).continuousAt.eventually_ne hne)] with p hp hh
  rw [hp]
  change U .volume (0,p.2)*U .invVolume (0,p.2)=1
  dsimp only [U]
  rw [init .volume,init .invVolume]
  exact mul_inv_cancel₀ hh

def delta3 (i j : Axis) : ℂ := if i=j then 1 else 0
def prod3 (A B : Axis → Axis → ℂ) (i j : Axis) := tri fun k => A i k * B k j
private theorem assoc3 (A B C : Axis → Axis → ℂ) (i j : Axis) :
    prod3 (prod3 A B) C i j = prod3 A (prod3 B C) i j := by simp [prod3,tri]; ring
private theorem id_left3 (A : Axis → Axis → ℂ) (i j : Axis) : prod3 delta3 A i j = A i j := by
  fin_cases i <;> simp [prod3,tri,delta3]
private theorem block_product (A B : Tensor) (hp : ∀ a b, prod2 A B a b = ident a b) (i j : Axis) :
    prod3 (block 1 (fun _ => 0) A) (block 1 (fun _ => 0) B) i j = delta3 i j := by
  have h₀ := hp 0 0
  have h₁ := hp 0 1
  have h₂ := hp 1 0
  have h₃ := hp 1 1
  simp [prod2,tr2,ident] at h₀ h₁ h₂ h₃
  have b00 (T : Tensor) : block 1 (fun _ => 0) T 0 0 = 1 := rfl
  have b01 (T : Tensor) : block 1 (fun _ => 0) T 0 1 = 0 := rfl
  have b02 (T : Tensor) : block 1 (fun _ => 0) T 0 2 = 0 := rfl
  have b10 (T : Tensor) : block 1 (fun _ => 0) T 1 0 = 0 := rfl
  have b11 (T : Tensor) : block 1 (fun _ => 0) T 1 1 = T 0 0 := rfl
  have b12 (T : Tensor) : block 1 (fun _ => 0) T 1 2 = T 0 1 := rfl
  have b20 (T : Tensor) : block 1 (fun _ => 0) T 2 0 = 0 := rfl
  have b21 (T : Tensor) : block 1 (fun _ => 0) T 2 1 = T 1 0 := rfl
  have b22 (T : Tensor) : block 1 (fun _ => 0) T 2 2 = T 1 1 := rfl
  fin_cases i <;> fin_cases j <;> norm_num [prod3,tri,delta3,b00,b01,b02,b10,b11,b12,b20,b21,b22,h₀,h₁,h₂,h₃]
theorem initial_inverse (n : Bool) (y : I → ℝ) :
    ∀ᶠ z : X in 𝓝 0, ∀ i j, prod3 (fun a b => initial n y (.metric a b) z)
      (fun a b => initial n y (.inv a b) z) i j = delta3 i j := by
  let F := fun x : X => fun i j : I => (prescribed n y).metric i j (cylinderMap x)
  have hF (a b) : AnalyticAt ℂ (fun x => F x a b) 0 := by
    have h := (prescribed_data_analytic n y).1.1 a b
    exact (show AnalyticAt ℂ _ (cylinderMap 0) by simpa using h).comp (cylinderMap.analyticAt 0)
  have hdet : AnalyticAt ℂ (fun x => det (F x)) 0 :=
    ((hF 0 0).mul (hF 1 1)).sub ((hF 0 1).mul (hF 1 0))
  have hn : det (F 0) ≠ 0 := by
    have hh : F 0 = h (embed y) := by
      let H := fun z => h (shift y z)
      let D₀ := fun z => freeVelocity n (shift y z)
      change freeMetric H D₀ (cylinderMap 0) = _
      rw [map_zero,show (0:Treelabs.Cauchy.Cylinder)=(0,0) from rfl,freeMetric_zero]
      simp only [H,shift,add_zero]
    rw [hh,regular_seed_determinant]
    exact pow_ne_zero _ (div_ne_zero (by norm_num) (pow_ne_zero _ (center_data y)))
  obtain ⟨r,hr,ε,hε,hg⟩ := seed_gauge_transport n y
  have hb := isOpen_ball.mem_nhds (mem_ball_self (lt_min hr hε) : (0:X) ∈ ball 0 (min r ε))
  filter_upwards [hb,hdet.continuousAt.eventually_ne hn] with x hx hnx
  have hh : ‖x‖ < min r ε := by simpa using hx
  have hA : ‖angularMap x‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun k => norm_le_pi_norm x k.succ
  have hGauge := hg (x 0) ((norm_le_pi_norm x 0).trans_lt (hh.trans_le (min_le_right ..))) (angularMap x)
    (hA.trans_lt (hh.trans_le (min_le_left ..)))
  have hsc : slice n y .z x * slice n y .v x = 1 := by
    unfold slice; rw [hGauge.1,hGauge.2.1,← Complex.exp_add]; simp
  have pair (a b : I) : prod2 (metric2 n y x) (inv2 n y x) a b = ident a b := by
    have hI (i j : I) : inv2 n y x i j = slice n y .v x * inverse (F x) i j := rfl
    have hG (i j : I) : metric2 n y x i j = slice n y .z x * F x i j := rfl
    calc
      _ = (slice n y .z x * slice n y .v x) * prod2 (F x) (inverse (F x)) a b := by
        simp only [prod2,tr2,hI,hG]; ring
      _ = _ := by rw [hsc,one_mul,inverse_left _ hnx]
  intro i j
  exact block_product _ _ pair i j
end Treelabs.TimeGauge
