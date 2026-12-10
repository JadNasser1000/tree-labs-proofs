import MaxwellEvolution

noncomputable section
namespace Treelabs.SeedGauss
open Treelabs.Directions Treelabs.TimeChart Treelabs.EvolutionProgram Treelabs.TimeEvolution
open Treelabs.SeedTime Treelabs.SeedCharts Treelabs.MaxwellEvolution Metric Filter
open scoped Topology
set_option maxHeartbeats 1800000

/-- In Gaussian distance on the initial slice, densitizing the prescribed
parallel electric field and forming F₁₂ cancels the conformal area factor.
The sign of F₁₂ is the orientation sign of the actual stereographic chart. -/
theorem prescribed_fluxes (n : Bool) (y : I → ℝ) :
    let weight := fun z => 4/(b (shift y z)^2)
    let ini := initial n y
    (ini (.electric 0) =ᶠ[𝓝 0] (fun x => weight (angularMap x)*electric n (shift y (angularMap x)))) ∧
    (ini (.magnetic 1 2) =ᶠ[𝓝 0] (fun x => areaSign n*weight (angularMap x)*magnetic n (shift y (angularMap x)))) := by
  obtain ⟨r,hr,ε,hε,ht⟩ := seed_gauge_transport n y
  have hn : ∀ᶠ x : X in 𝓝 0, x ∈ ball 0 (min r ε) := isOpen_ball.mem_nhds (mem_ball_self (lt_min hr hε) : (0:X) ∈ ball 0 (min r ε))
  have hg : ∀ᶠ x : X in 𝓝 0, _ := hn.mono fun x hx => by
    have hp : ‖x‖ < min r ε := by simpa using hx
    have hA : ‖angularMap x‖ ≤ ‖x‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun k => norm_le_pi_norm x k.succ
    exact ht (x 0) ((norm_le_pi_norm x 0).trans_lt (hp.trans_le (min_le_right ..))) (angularMap x)
      (hA.trans_lt (hp.trans_le (min_le_left ..)))
  constructor <;> filter_upwards [hg] with x hx
  · simp only [initial,ite_true,vol,slice,hx.1,hx.2.2.1,Complex.exp_neg]
    field_simp
  · simp only [initial,ite_true, and_self,vol,slice,hx.1,hx.2.2.2,Complex.exp_neg]
    field_simp

private theorem normal_flux_constant (f : X → ℂ) (g : Treelabs.Nagumo.Point → ℂ)
    (h : AnalyticAt ℂ f 0) (e : f =ᶠ[𝓝 0] fun x => g (angularMap x)) :
    D 0 f =ᶠ[𝓝 0] 0 := by
  have hv : angularMap (axis 0) = 0 := by funext i; fin_cases i <;> simp [angularMap,axis]
  filter_upwards [e.eventuallyEq_nhds,h.eventually_analyticAt] with x he ha
  let line (s : ℂ) := x+s • axis 0
  have hl : HasDerivAt line (axis 0) 0 := by simpa [line] using ((hasDerivAt_id (0:ℂ)).smul_const (axis 0)).const_add x
  have h0 : line 0 = x := by simp [line]
  have diffF := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have hline : Filter.Tendsto line (𝓝 0) (𝓝 x) := h0 ▸ hl.continuousAt
  have eqn : f ∘ line =ᶠ[𝓝 0] fun _ => g (angularMap x) := by
    filter_upwards [he.comp_tendsto hline] with s hs
    simpa [line,hv] using hs
  exact diffF.deriv.symm.trans (eqn.deriv_eq.trans (hasDerivAt_const 0 _).deriv)

private theorem initial_skew (n : Bool) (y : I → ℝ) (i j : Axis) (z : X) :
    initial n y (.magnetic i j) z + initial n y (.magnetic j i) z = 0 := by
  fin_cases i <;> fin_cases j <;> simp [initial]

/-- Both independent Maxwell constraints vanish on an open four-dimensional
neighborhood in each real-center seed chart, in the evolved flux variables. -/
theorem seed_gauss (n : Bool) (y : I → ℝ) :
    let U := solution (-3) (initial n y)
    ∀ᶠ p : Event in 𝓝 0, magneticGauss U p = 0 ∧ electricGauss U p = 0 := by
  let ini := initial n y
  let U := solution (-3) ini
  have hi := initial_analytic n y
  have hb := (magnetic_propagation (-3) ini hi).2
  have he := electric_propagation (-3) ini hi (initial_skew n y)
  obtain ⟨fE,fB⟩ := prescribed_fluxes n y
  have ce := normal_flux_constant _ (fun z => 4/(b (shift y z)^2)*electric n (shift y z)) (hi (.electric 0)) fE
  have cb := normal_flux_constant _ (fun z => areaSign n*(4/(b (shift y z)^2))*magnetic n (shift y z)) (hi (.magnetic 1 2)) fB
  obtain ⟨init,ha⟩ := solution_equations (-3) ini hi
  have hs (x : X) (hh : ∀ i, AnalyticAt ℂ (U i) (0,x)) (a : Axis) (i) :
      space a (U i) (0,x) = D a (ini i) x := by
    rw [space_line (0,x) a (hh i)]
    congr 2
    exact funext (init i)
  have pr : Tendsto (fun p : Event => p.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  have pr₀ : Tendsto (fun p : Event => ((0:ℂ),p.2)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  filter_upwards [hb,he,pr ce,pr cb,pr₀ ha] with p hB hE hzE hzB hh
  rw [hB,hE]
  change (space 0 (U (.magnetic 1 2)) (0,p.2) + space 1 (U (.magnetic 2 0)) (0,p.2) +
    space 2 (U (.magnetic 0 1)) (0,p.2) = 0) ∧
    space 0 (U (.electric 0)) (0,p.2) + space 1 (U (.electric 1)) (0,p.2) +
    space 2 (U (.electric 2)) (0,p.2) = 0
  simp only [hs _ hh.1]
  change D 0 (initial n y (.electric 0)) p.2 = 0 at hzE
  change D 0 (initial n y (.magnetic 1 2)) p.2 = 0 at hzB
  have zeroD (a : Axis) : D a (fun _ : X => (0:ℂ)) p.2 = 0 := by simp [D]
  change (_ + D 1 (fun _ => 0) p.2 + D 2 (fun _ => 0) p.2 = 0) ∧
    (_ + D 1 (fun _ => 0) p.2 + D 2 (fun _ => 0) p.2 = 0)
  simp only [zeroD,add_zero]
  exact ⟨hzB,hzE⟩
end Treelabs.SeedGauss
