import RoundCurvature

/-! The scalar curvature of the real-chart metric `y ↦ h (embed y)`, computed with real
Fréchet derivatives, is 2. Real derivatives of the restriction of a holomorphic function to
the real chart are its complex coordinate derivatives, so the real curvature is the slice
curvature of `RoundCurvature`. -/
noncomputable section
namespace Treelabs.RealCurvature
open Treelabs.SeedCharts Treelabs.Nagumo Treelabs.Cauchy Filter
open scoped Topology
set_option maxHeartbeats 2000000

/-- Real partial derivative in a chart of the sphere. -/
def Dr (i : I) (f : (I → ℝ) → ℂ) (y : I → ℝ) : ℂ := fderiv ℝ f y (Pi.single i 1)
def realGa (q : (I → ℝ) → Tensor) (y : I → ℝ) (k a c : I) : ℂ :=
  tr2 fun l => inverse (q y) k l *
    (Dr a (fun x => q x l c) y + Dr c (fun x => q x l a) y - Dr l (fun x => q x a c) y)/2
def realScalar (q : (I → ℝ) → Tensor) (y : I → ℝ) : ℂ :=
  tr2 fun a => tr2 fun c => inverse (q y) a c * tr2 (fun k =>
    Dr k (fun x => realGa q x k a c) y - Dr c (fun x => realGa q x k a k) y +
    tr2 (fun l => realGa q y k k l*realGa q y l a c - realGa q y k c l*realGa q y l a k))

/-- `embed` as a continuous real-linear map. -/
private def embedL : (I → ℝ) →L[ℝ] Point :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
private theorem embed_deriv (y : I → ℝ) : HasFDerivAt embed embedL y := embedL.hasFDerivAt
private theorem embedL_axis (i : I) : embedL (Pi.single i 1) = axis i := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [embedL,axis]

/-- A real partial derivative of the restriction of a holomorphic function to the real chart
is its complex coordinate derivative. -/
theorem Dr_embed (i : I) (F : Point → ℂ) (y : I → ℝ) (hF : DifferentiableAt ℂ F (embed y)) :
    Dr i (fun x => F (embed x)) y = D i F (embed y) := by
  have hc := ((hF.hasFDerivAt.restrictScalars ℝ).comp y (embed_deriv y)).fderiv
  change fderiv ℝ (F ∘ embed) y (Pi.single i 1) = fderiv ℂ F (embed y) (axis i)
  rw [hc,← embedL_axis i]
  rfl

theorem realGa_embed (h0 : Point → Tensor) (y : I → ℝ)
    (hh : ∀ i j, DifferentiableAt ℂ (fun w => h0 w i j) (embed y)) (k a c : I) :
    realGa (fun x => h0 (embed x)) y k a c = sliceGa h0 (embed y) k a c := by
  simp only [realGa,sliceGa,Dr_embed _ (fun w => h0 w _ _) y (hh _ _)]

theorem realScalar_embed (h0 : Point → Tensor) (y : I → ℝ)
    (hh : ∀ i j, AnalyticAt ℂ (fun w => h0 w i j) (embed y)) (hdet : det (h0 (embed y)) ≠ 0) :
    realScalar (fun x => h0 (embed x)) y = sliceScalar h0 (embed y) := by
  have hi (i j : I) : AnalyticAt ℂ (fun w => inverse (h0 w) i j) (embed y) := by
    unfold inverse det; split_ifs <;> fun_prop (disch := exact hdet)
  have hd (i j k : I) : AnalyticAt ℂ (D k (fun w => h0 w i j)) (embed y) :=
    ((ContinuousLinearMap.apply ℂ ℂ (axis k)).analyticAt _).comp (hh i j).fderiv
  have hΓ (k a c : I) : AnalyticAt ℂ (fun w => sliceGa h0 w k a c) (embed y) := by
    unfold sliceGa tr2; fun_prop
  have hev : ∀ᶠ x in 𝓝 y, ∀ i j, AnalyticAt ℂ (fun w => h0 w i j) (embed x) := by
    have h1 : ∀ᶠ w in 𝓝 (embed y), ∀ i j, AnalyticAt ℂ (fun w => h0 w i j) w := by
      simp only [eventually_all]; exact fun i j => (hh i j).eventually_analyticAt
    exact (embed_deriv y).continuousAt.tendsto.eventually h1
  have hT (i k a c : I) : Dr i (fun x => realGa (fun x => h0 (embed x)) x k a c) y =
      D i (fun w => sliceGa h0 w k a c) (embed y) := by
    have he : (fun x => realGa (fun x => h0 (embed x)) x k a c) =ᶠ[𝓝 y]
        fun x => sliceGa h0 (embed x) k a c :=
      hev.mono fun x hx => realGa_embed h0 x (fun i j => (hx i j).differentiableAt) k a c
    rw [← Dr_embed i (fun w => sliceGa h0 w k a c) y (hΓ k a c).differentiableAt]
    unfold Dr; rw [he.fderiv_eq]
  simp only [realScalar,sliceScalar,hT,realGa_embed h0 y fun i j => (hh i j).differentiableAt]

/-- The round metric in a real stereographic chart has scalar curvature 2. -/
theorem round_realScalar (y : I → ℝ) : realScalar (fun x => h (embed x)) y = 2 := by
  have hp : AnalyticAt ℂ (fun w : Point => ((0:ℂ),w)) (embed y) := analyticAt_const.prod analyticAt_id
  have hh (i j : I) : AnalyticAt ℂ (fun w => h w i j) (embed y) := (metric_analytic y i j).comp hp
  have hdet : det (h (embed y)) ≠ 0 := by
    rw [regular_seed_determinant]
    exact pow_ne_zero _ (div_ne_zero (by norm_num) (pow_ne_zero _ (center_data y)))
  rw [realScalar_embed h y hh hdet,round_slice_scalar _ (center_data y)]

theorem realScalar_congr (q r : (I → ℝ) → Tensor) (hqr : ∀ x, q x = r x) (y : I → ℝ) :
    realScalar q y = realScalar r y := by
  rw [show q = r from funext hqr]

end Treelabs.RealCurvature
