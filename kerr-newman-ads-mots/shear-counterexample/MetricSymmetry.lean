import InverseMetric

noncomputable section
namespace Treelabs.MetricSymmetry
open Treelabs.Directions Treelabs.EvolutionProgram Treelabs.TimeEvolution Treelabs.SeedTime
open Treelabs.SeedCharts Treelabs.Cauchy Treelabs.Nagumo Metric Filter
open scoped Topology
set_option maxHeartbeats 1800000
private def Sym (A : Tensor) := ∀ i j, A i j = A j i
private def transpose (A : Tensor) : Tensor := fun i j => A j i
private theorem tr_prod (A B : Tensor) :
    transpose (prod2 A B) = prod2 (transpose B) (transpose A) := by
  funext i j; simp [transpose,prod2,tr2]; ring
private theorem tr_eq {A : Tensor} (h : Sym A) : transpose A = A := funext fun i => funext fun j => h j i
private theorem metric_sym (p : Cylinder) : Sym (metric p) := by
  intro i j; unfold metric ident; by_cases e : i=j
  · subst j; rfl
  · simp [e,Ne.symm e]
private theorem h_sym (z : Point) : Sym (h z) := metric_sym (0,z)
private theorem shear_sym (n : Bool) (z : Point) : Sym (shear n z) := by
  intro i j; unfold shear; rw [h_sym z i j]; ring
private theorem ingoing_sym (z : Point) : Sym (ingoing z) := by
  intro i j; simp only [ingoing,shear_sym true z i j]
private theorem forms_sym (n : Bool) (z : Point) : Sym (areaSecond n z) ∧ Sym (extrinsic n z) := by
  have hs := shear_sym n z
  exact ⟨fun i j => by simp only [areaSecond,hs i j,ingoing_sym z i j],
    fun i j => by simp only [extrinsic,hs i j,ingoing_sym z i j]⟩

private theorem square_sym (H D₀ : Tensor) (hH : Sym H) (hD : Sym (prod2 H D₀)) :
    Sym (prod2 H (prod2 D₀ D₀)) := by
  have self : prod2 (transpose D₀) H = prod2 H D₀ := by
    exact ((congrArg (prod2 (transpose D₀)) (tr_eq hH)).symm.trans (tr_prod H D₀).symm).trans (tr_eq hD)
  have tr : transpose (prod2 H (prod2 D₀ D₀)) = prod2 H (prod2 D₀ D₀) := by
      rw [tr_prod,tr_prod,tr_eq hH,product_assoc,self,← product_assoc,self,product_assoc]
  exact fun i j => congrFun (congrFun tr j) i
private theorem fiber_sym (h0 D0 : Point → Tensor) (p : Cylinder) (hs : Sym (h0 p.2))
    (hv : Sym (prod2 (h0 p.2) (D0 p.2))) : Sym (freeMetric h0 D0 p) := by
  intro i j
  change freeMetric h0 D0 (p.1,p.2) i j = _
  rw [free_metric_fiber,free_metric_fiber]
  rw [hs i j,hv i j,square_sym _ _ hs hv i j]

private theorem recover_pair {q h x y A : ℂ} (a : (q*h+2*x)/2=A) (b : (q*h+2*y)/2=A) : x=y := by
  linear_combination a-b
private theorem null_inv (H : Tensor) (hd : det H = 0) : inverse H = fun _ _ => 0 := by
  funext a b; simp [inverse,hd]
private theorem null_velocity (H T : Tensor) (hd : det H = 0) :
    (fun i j => prod2 (inverse H) T i j - trace (prod2 (inverse H) T)/2*ident i j) =
      (fun _ _ => (0:ℂ)) := by
  funext i j; simp [null_inv H hd,prod2,tr2,trace]
private theorem free_sym (n : Bool) (y : I → ℝ) (p : Cylinder) :
    Sym (fun i j => (prescribed n y).metric i j p) := by
  let w := shift y p.2
  let H := h w
  let D₀ := freeVelocity n w
  have hH : Sym H := h_sym w
  have hD : Sym (prod2 H D₀) := by
    by_cases hd : det H ≠ 0
    · have hA := (forms_sym n w).1
      intro i j
      have a := area_jet_recovery n w hd i j
      have b := area_jet_recovery n w hd j i
      change prod2 (h w) (freeVelocity n w) i j = prod2 (h w) (freeVelocity n w) j i
      dsimp only at a b
      rw [h_sym w i j] at a
      rw [hA i j] at a
      exact recover_pair a b
    · have dz : D₀ = fun _ _ => 0 := null_velocity H (areaSecond n w) (not_ne_iff.mp hd)
      intro i j; simp [dz,prod2,tr2]
  exact fiber_sym (fun z => h (shift y z)) (fun z => freeVelocity n (shift y z)) p hH hD

private theorem block_sym (c : ℂ) (v : I → ℂ) (T : Tensor) (s : Sym T) (i j : Axis) :
    block c v T i j = block c v T j i := by
  refine Fin.cases ?_ (fun a => ?_) i
  · exact Fin.cases rfl (fun _ => rfl) j
  · exact Fin.cases rfl (fun b => s a b) j

theorem initial_sym (n : Bool) (y : I → ℝ) (z : X) (i j : Axis) :
    initial n y (.metric i j) z = initial n y (.metric j i) z ∧
    initial n y (.second i j) z = initial n y (.second j i) z := by
  have hm (a b) : metric2 n y z a b = metric2 n y z b a :=
    congrArg (fun v => slice n y .z z*v) (free_sym n y (cylinderMap z) a b)
  have ht (a b : I) : (prescribed n y).tangential a b (cylinderMap z) =
      (prescribed n y).tangential b a (cylinderMap z) := (forms_sym n (shift y (angularMap z))).2 a b
  have hk (a b) : tangentK n y z a b = tangentK n y z b a := by
    simp only [tangentK,ht a b,hm a b]
  exact ⟨block_sym 1 _ _ hm i j,block_sym 0 _ _ hk i j⟩

/-- Symmetry holds for the actual evolved metric and second form, throughout
a common open neighborhood of each chart center. -/
theorem seed_symmetry (n : Bool) (y : I → ℝ) :
    let U := solution (-3) (initial n y)
    ∀ᶠ p : Event in 𝓝 0, ∀ i j, U (.metric i j) p = U (.metric j i) p ∧
      U (.second i j) p = U (.second j i) p := by
  let ini := initial n y
  let U := solution (-3) ini
  have hi := initial_analytic n y
  obtain ⟨init,eqn⟩ := solution_equations (-3) ini hi
  have ha (i) := joint_time_analytic (-3) ini hi i
  have preserve (a b : Slot) (init_eq : ∀ x, ini a x = ini b x)
      (der : time (U a) =ᶠ[𝓝 0] time (U b)) : U a =ᶠ[𝓝 0] U b := by
    have dz : time (U a - U b) =ᶠ[𝓝 0] 0 := by
      filter_upwards [der,eqn] with p hd hp
      have hh := ((hp.1 a).differentiableAt.hasFDerivAt.sub (hp.1 b).differentiableAt.hasFDerivAt).fderiv
      change fderiv ℂ (U a-U b) p dt = 0
      rw [hh]; exact sub_eq_zero.mpr hd
    filter_upwards [constant_time ((ha a).sub (ha b)) dz] with p hp
    apply sub_eq_zero.mp
    exact hp.trans (sub_eq_zero.mpr ((init a _).trans ((init_eq _).trans (init b _).symm)))
  have sk (i j : Axis) : U (.second i j) =ᶠ[𝓝 0] U (.second j i) := by
    apply preserve _ _ (fun z => (initial_sym n y z i j).2)
    filter_upwards [eqn] with p hp
    exact (hp.2 _).trans ((congrArg (fun P => Treelabs.EinsteinEvolution.evaluate
      (fun k z => U k (p.1,z)) P p.2) (Treelabs.EinsteinEvolution.second_equation_symmetric (-3) i j)).trans (hp.2 _).symm)
  apply Filter.eventually_all.mpr; intro i
  apply Filter.eventually_all.mpr; intro j
  apply Filter.Eventually.and _ (sk i j)
  apply preserve _ _ (fun z => (initial_sym n y z i j).1)
  filter_upwards [eqn,sk i j] with p hp hs
  exact (hp.2 (.metric i j)).trans ((congrArg (fun c : ℂ => ((2:ℝ):ℂ)*c) hs).trans (hp.2 (.metric j i)).symm)
end Treelabs.MetricSymmetry
