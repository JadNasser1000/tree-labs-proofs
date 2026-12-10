import MetricSymmetry

noncomputable section
namespace Treelabs.SeedSignature
open Treelabs.Directions Treelabs.EvolutionProgram Treelabs.TimeEvolution Treelabs.SeedTime
open Treelabs.SeedCharts Treelabs.MetricSymmetry Treelabs.RealTime Metric Filter
open scoped Topology
set_option maxHeartbeats 1800000
abbrev RealEvent := ℝ × Space
def includeReal : RealEvent →L[ℝ] Event :=
  Complex.ofRealCLM.prodMap liftSpace
def spatial (n : Bool) (y : I → ℝ) (p : RealEvent) (i j : Axis) :=
  (solution (-3) (initial n y) (.metric i j) (includeReal p)).re
def quad (g : Axis → Axis → ℝ) (v : Space) :=
  v 0*(g 0 0*v 0+g 0 1*v 1+g 0 2*v 2)+v 1*(g 1 0*v 0+g 1 1*v 1+g 1 2*v 2)+
  v 2*(g 2 0*v 0+g 2 1*v 1+g 2 2*v 2)
def det3 (g : Axis → Axis → ℝ) :=
  g 0 0*(g 1 1*g 2 2-g 1 2*g 2 1)-g 0 1*(g 1 0*g 2 2-g 1 2*g 2 0)+
    g 0 2*(g 1 0*g 2 1-g 1 1*g 2 0)

private theorem sylvester (g : Axis → Axis → ℝ) (hs : ∀ a b, g a b = g b a)
    (ha : 0 < g 0 0) (hP : 0 < g 0 0*g 1 1-(g 0 1)^2) (hD : 0 < det3 g)
    (v : Space) (hn : v ≠ 0) : 0 < quad g v := by
  let a := g 0 0
  let b := g 0 1
  let c := g 0 2
  let P := a*g 1 1-b^2
  let L := a*v 0+b*v 1+c*v 2
  let M := P*v 1+(a*g 1 2-b*c)*v 2
  have hp : 0 < P := hP
  have ha' : 0 < a := ha
  have dec : a*P*quad g v = P*L^2+M^2+a*det3 g*(v 2)^2 := by
    simp only [a,b,c,P,L,M,quad,det3,hs 1 0,hs 2 0,hs 2 1]; ring
  by_contra! hh
  have hq := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha'.le hp.le) hh
  have hz : v 2 = 0 := by
    by_contra hv
    nlinarith only [dec,hq,mul_nonneg hp.le (sq_nonneg L),sq_nonneg M,
      mul_pos (mul_pos ha' hD) (sq_pos_of_ne_zero hv)]
  rw [hz] at dec
  simp only [zero_pow (by decide : (2:Nat)≠0),mul_zero,add_zero] at dec
  have hm : M=0 := by
    by_contra hv
    linarith only [dec,hq,mul_nonneg hp.le (sq_nonneg L),sq_pos_of_ne_zero hv]
  have hl : L=0 := by
    by_contra hv
    linarith only [dec,hq,mul_pos hp (sq_pos_of_ne_zero hv),sq_nonneg M]
  have h1 : v 1 = 0 := by
    simp only [M,hz,mul_zero,add_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left hp.ne'
  have h0 : v 0 = 0 := by
    simp only [L,hz,h1,mul_zero,add_zero] at hl
    exact (mul_eq_zero.mp hl).resolve_left ha'.ne'
  exact hn (funext fun i => by fin_cases i <;> assumption)

private def mat2 (y : I → ℝ) (i j : I) := (h (embed y) i j).re
private theorem real_h (y : I → ℝ) (i j : I) : h (embed y) i j = (mat2 y i j:ℂ) := by
  let u := y 0^2+y 1^2
  have e : h (embed y) i j = ((4/(1+u)^2*(if i=j then 1 else 0):ℝ):ℂ) := by
    by_cases he : i=j <;> simp [he,u,h,metric,ident,b,t,embed]
  simp only [mat2,e,Complex.ofReal_re]
private theorem principal_seed (y : I → ℝ) : 0 < mat2 y 0 0 ∧
    0 < mat2 y 0 0*mat2 y 1 1-mat2 y 0 1*mat2 y 1 0 := by
  let u := y 0^2+y 1^2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hd : 0 < 1+u := by linarith
  have e (i j : I) : h (embed y) i j = ((4/(1+u)^2*(if i=j then 1 else 0):ℝ):ℂ) := by
    by_cases he : i=j <;> simp [he,u,h,metric,ident,b,t,embed]
  have m (i j : I) : mat2 y i j = 4/(1+u)^2*(if i=j then 1 else 0) := congrArg Complex.re (e i j)
  have hp : 0 < 4/(1+u)^2 := by positivity
  constructor
  · rw [m]; simpa using hp
  · rw [m,m,m,m]; simp; positivity

private theorem center_metric (n : Bool) (y : I → ℝ) (i j : Axis) :
    spatial n y 0 i j =
      (block 1 (fun _ => 0) (h (embed y)) i j).re := by
  have h₀ := (solution_equations (-3) (initial n y) (initial_analytic n y)).1
  have hZ : slice n y .z 0 = 1 := by
    have hh (d : Treelabs.CollarProgram.Background) (v : Treelabs.CollarProgram.Slot → Treelabs.Nagumo.Field)
        (z : Treelabs.Nagumo.Point) (i : Treelabs.CollarProgram.Slot) :
        Treelabs.Cauchy.canonical d v 0 i z = v i z := by
      simp [Treelabs.Cauchy.canonical,Treelabs.Cauchy.total,zero_pow_eq,Treelabs.Cauchy.series,Treelabs.Cauchy.formal]
    exact hh _ (seedCorner n y) _ .z
  have hG : metric2 n y 0 = h (embed y) := by
    funext a b
    simp only [metric2,hZ,one_mul,prescribed,background,map_zero]
    change freeMetric _ _ ((0:ℂ),0) a b = _
    rw [freeMetric_zero]; simp only [shift,add_zero]
  unfold spatial; rw [map_zero]
  change (solution (-3) (initial n y) _ (0,0)).re = _
  rw [h₀]
  change (block 1 _ (metric2 n y 0) i j).re = _
  rw [hG]

private theorem minors_open (G : RealEvent → Axis → Axis → ℝ)
    (cont : ∀ i j, ContinuousAt (fun p => G p i j) 0)
    (h0 : 0<G 0 0 0) (h1 : 0<G 0 0 0*G 0 1 1-(G 0 0 1)^2) (h2 : 0<det3 (G 0)) :
    ∀ᶠ p : RealEvent in 𝓝 0, 0<G p 0 0 ∧ 0<G p 0 0*G p 1 1-(G p 0 1)^2 ∧ 0<det3 (G p) := by
  have positive (f : RealEvent → ℝ) (h : ContinuousAt f 0) (h0 : 0<f 0) :
      ∀ᶠ p in 𝓝 0, 0 < f p := continuousAt_const.eventually_lt h h0
  have ha := positive _ (cont 0 0) h0
  have hP := positive _ (((cont 0 0).mul (cont 1 1)).sub ((cont 0 1).pow 2)) h1
  have minor (a b c d e f g h : Axis) :=
    ((cont a b).mul (cont c d)).sub ((cont e f).mul (cont g h))
  have dcont : ContinuousAt (fun p => det3 (G p)) 0 :=
    (((cont 0 0).mul (minor 1 1 2 2 1 2 2 1)).sub
      ((cont 0 1).mul (minor 1 0 2 2 1 2 2 0))).add ((cont 0 2).mul (minor 1 0 2 1 1 1 2 0))
  exact ha.and (hP.and (positive _ dcont h2))

private theorem block_minors (q : Axis → Axis → ℝ) (a b c e : ℝ)
    (h00 : q 0 0=1) (h01 : q 0 1=0) (h02 : q 0 2=0) (h11 : q 1 1=a)
    (h12 : q 1 2=b) (h21 : q 2 1=c) (h22 : q 2 2=e) (ha : 0<a) (hd : 0<a*e-b*c) :
    0<q 0 0 ∧ 0<q 0 0*q 1 1-(q 0 1)^2 ∧ 0<det3 q := by
  simp [det3,h00,h01,h02,h11,h12,h21,h22,ha,hd]

private theorem lift_minors (H : Tensor)
    (hp : 0 < (H 0 0).re ∧ 0 < (H 0 0).re*(H 1 1).re-(H 0 1).re*(H 1 0).re) :
    let q := fun i j => (block 1 (fun _ => 0) H i j).re
    0<q 0 0 ∧ 0<q 0 0*q 1 1-(q 0 1)^2 ∧ 0<det3 q :=
  block_minors (fun i j => (block 1 (fun _ => 0) H i j).re) (H 0 0).re (H 0 1).re (H 1 0).re (H 1 1).re
    rfl rfl rfl rfl rfl rfl rfl hp.1 hp.2

private theorem center_minors (n : Bool) (y : I → ℝ) :
    let g := spatial n y 0
    0<g 0 0 ∧ 0<g 0 0*g 1 1-(g 0 1)^2 ∧ 0<det3 g := by
  let H := h (embed y)
  let q : Axis → Axis → ℝ := fun i j => (block 1 (fun _ => 0) H i j).re
  have hq : spatial n y 0 = q := funext fun i => funext fun j => center_metric n y i j
  dsimp only
  rw [hq]
  exact lift_minors H (principal_seed y)

/-- The real evolved spatial metric is positive definite near every point
of the prescribed sphere. Gaussian proper time contributes the single
negative direction. -/
theorem seed_signature (n : Bool) (y : I → ℝ) :
    ∀ᶠ p : RealEvent in 𝓝 0, (∀ i j, spatial n y p i j = spatial n y p j i) ∧
      ∀ v : Space, v ≠ 0 → 0 < quad (spatial n y p) v := by
  let G := spatial n y
  have cont (i j) : ContinuousAt (fun p : RealEvent => G p i j) 0 := by
    have h := (joint_time_analytic (-3) (initial n y) (initial_analytic n y) (.metric i j)).continuousAt
    have hh : ContinuousAt (solution (-3) (initial n y) (.metric i j)) (includeReal 0) := by simpa only [map_zero] using h
    exact Complex.continuous_re.continuousAt.comp (hh.comp includeReal.continuous.continuousAt)
  obtain ⟨a,b,c⟩ := center_minors n y
  have minors := minors_open G cont a b c
  have hc : Tendsto includeReal (𝓝 0) (𝓝 0) := by
    have hc := includeReal.continuous.tendsto (0:RealEvent)
    rwa [map_zero] at hc
  filter_upwards [hc (seed_symmetry n y),minors] with p hs hm
  have sym (i j : Axis) : G p i j = G p j i := congrArg Complex.re (hs i j).1
  exact ⟨sym,sylvester (G p) sym hm.1 hm.2.1 hm.2.2⟩
end Treelabs.SeedSignature
