import SeedCollar

/-! The scalar curvature fed to the collar constraint at the initial sphere.
`leafScalar` only takes tangential derivatives, so on the initial slice it only
sees the restriction of the leaf metric, which is the unit round metric
`4 δ/(1+|z|²)²`; its scalar curvature is 2. -/
noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Nagumo Treelabs.Cauchy Treelabs.CollarProgram Filter
open scoped Topology
set_option maxHeartbeats 2000000

/-- Christoffel symbols of a metric given on the slice only. -/
def sliceGa (h0 : Point → Tensor) (w : Point) (k a c : I) :=
  tr2 fun l => inverse (h0 w) k l *
    (D a (fun q => h0 q l c) w + D c (fun q => h0 q l a) w - D l (fun q => h0 q a c) w)/2
/-- Scalar curvature of a metric given on the slice only. -/
def sliceScalar (h0 : Point → Tensor) (w : Point) :=
  tr2 fun a => tr2 fun c => inverse (h0 w) a c * tr2 (fun k =>
    D k (fun q => sliceGa h0 q k a c) w - D c (fun q => sliceGa h0 q k a k) w +
    tr2 (fun l => sliceGa h0 w k k l*sliceGa h0 w l a c - sliceGa h0 w k c l*sliceGa h0 w l a k))

/-- A tangential derivative on the initial slice only sees the restriction to the slice. -/
theorem tangD_slice (i : I) (F : JField) (z : Point) (hF : DifferentiableAt ℂ F (0,z)) :
    tangD i F (0,z) = D i (fun w => F (0,w)) z := by
  have hin : HasFDerivAt (fun w : Point => ((0:ℂ),w)) (ContinuousLinearMap.inr ℂ ℂ Point) z :=
    (ContinuousLinearMap.inr ℂ ℂ Point).hasFDerivAt
  have hc := (hF.hasFDerivAt.comp z hin).fderiv
  change fderiv ℂ F (0,z) ((0:ℂ),axis i) = fderiv ℂ (F ∘ fun w : Point => ((0:ℂ),w)) z (axis i)
  rw [hc]; rfl

theorem ga_slice (g : Cylinder → Tensor) (z : Point)
    (hg : ∀ i j, DifferentiableAt ℂ (fun p => g p i j) (0,z)) (k a c : I) :
    ga g (0,z) k a c = sliceGa (fun w => g (0,w)) z k a c := by
  simp only [ga,sliceGa,tangD_slice _ _ _ (hg _ _)]

/-- The leaf scalar curvature on the initial slice is the scalar curvature of the restricted metric. -/
theorem leafScalar_slice (g : Cylinder → Tensor) (z : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun p => g p i j) (0,z)) (hdet : det (g (0,z)) ≠ 0) :
    leafScalar g (0,z) = sliceScalar (fun w => g (0,w)) z := by
  have hgi (i j : I) : AnalyticAt ℂ (fun p => inverse (g p) i j) (0,z) := by
    unfold inverse det; split_ifs <;> fun_prop (disch := exact hdet)
  have hdg (i j k : I) : AnalyticAt ℂ (tangD k (fun p => g p i j)) (0,z) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0:ℂ),axis k)).analyticAt _).comp (hg i j).fderiv
  have hΓ (k i j : I) : AnalyticAt ℂ (fun p => ga g p k i j) (0,z) := by unfold ga tr2; fun_prop
  have hc : ContinuousAt (fun w : Point => ((0:ℂ),w)) z := by fun_prop
  have hev : ∀ᶠ w in 𝓝 z, ∀ i j, AnalyticAt ℂ (fun p => g p i j) (0,w) := by
    have h1 : ∀ᶠ p in 𝓝 ((0:ℂ),z), ∀ i j, AnalyticAt ℂ (fun p => g p i j) p := by
      simp only [eventually_all]; exact fun i j => (hg i j).eventually_analyticAt
    exact hc.tendsto.eventually h1
  have hT (i k a c : I) : tangD i (fun q => ga g q k a c) (0,z) =
      D i (fun w => sliceGa (fun w => g (0,w)) w k a c) z := by
    rw [tangD_slice _ _ _ (hΓ k a c).differentiableAt]
    have he : (fun w => ga g (0,w) k a c) =ᶠ[𝓝 z] fun w => sliceGa (fun w => g (0,w)) w k a c :=
      hev.mono fun w hw => ga_slice g w (fun i j => (hw i j).differentiableAt) k a c
    unfold D; rw [he.fderiv_eq]
  simp only [leafScalar,sliceScalar,hT,ga_slice g z fun i j => (hg i j).differentiableAt]

private theorem D_shift (c w : Point) (f : Field) (i : I) :
    D i (fun q => f (c+q)) w = D i f (c+w) := by
  unfold D; rw [fderiv_comp_add_left]

theorem sliceGa_shift (h0 : Point → Tensor) (c w : Point) (k a d : I) :
    sliceGa (fun z => h0 (c+z)) w k a d = sliceGa h0 (c+w) k a d := by
  have e (l d' i : I) : D i (fun q => h0 (c+q) l d') w = D i (fun q => h0 q l d') (c+w) :=
    D_shift c w (fun q => h0 q l d') i
  simp only [sliceGa,e]

theorem sliceScalar_shift (h0 : Point → Tensor) (c w : Point) :
    sliceScalar (fun z => h0 (c+z)) w = sliceScalar h0 (c+w) := by
  have e (k a d i : I) : D i (fun q => sliceGa h0 (c+q) k a d) w = D i (fun q => sliceGa h0 q k a d) (c+w) :=
    D_shift c w (fun q => sliceGa h0 q k a d) i
  simp only [sliceScalar,sliceGa_shift,e]

/-- For analytic free data the leaf scalar curvature at radial parameter 0 is that of `h0`,
whatever the conformal velocity `D0` is. -/
theorem freeMetric_leafScalar (h0 D0 : Point → Tensor) (z : Point)
    (hh : ∀ i j, AnalyticAt ℂ (fun w => h0 w i j) z)
    (hD : ∀ i j, AnalyticAt ℂ (fun w => D0 w i j) z) (hdet : det (h0 z) ≠ 0) :
    leafScalar (freeMetric h0 D0) (0,z) = sliceScalar h0 z := by
  have ha := (background_analytic h0 D0 D0 z hh hD hD hdet).1
  rw [leafScalar_slice (freeMetric h0 D0) z ha (by simpa only [freeMetric_zero] using hdet)]
  rw [show (fun w => freeMetric h0 D0 (0,w)) = h0 from funext fun w => freeMetric_zero h0 D0 w]

private theorem D_of (f : Field) (f' : Point →L[ℂ] ℂ) (z : Point) (i : I)
    (hf : HasFDerivAt f f' z) : D i f z = f' (axis i) := by
  unfold D; rw [hf.fderiv]

private theorem coord_deriv (a : I) (z : Point) :
    HasFDerivAt (fun w : Point => w a) (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ) z :=
  (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).hasFDerivAt

private theorem axis_coord (i a : I) : axis i a = ident a i := by
  fin_cases i <;> fin_cases a <;> simp [axis,ident]

private def bD (z : Point) : Point →L[ℂ] ℂ :=
  (2*z 0) • ContinuousLinearMap.proj 0 + (2*z 1) • ContinuousLinearMap.proj 1
private theorem b_deriv (z : Point) : HasFDerivAt b (bD z) z := by
  have h1 := (((coord_deriv 0 z).pow 2).add ((coord_deriv 1 z).pow 2)).const_add 1
  refine h1.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [bD]
private theorem bD_axis (z : Point) (i : I) : bD z (axis i) = 2*z i := by
  fin_cases i <;> simp [bD,axis]

private theorem div_deriv {f g : Field} {f' g' : Point →L[ℂ] ℂ} {z : Point}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hz : g z ≠ 0) :
    HasFDerivAt (fun w => f w/g w) (f z • (-(g z^2)⁻¹ • g') + (g z)⁻¹ • f') z := by
  simp only [div_eq_mul_inv]
  exact hf.mul ((hasDerivAt_inv hz).comp_hasFDerivAt z hg)

/-- Coordinate derivatives of the round metric in a stereographic chart. -/
theorem round_metric_deriv (z : Point) (hb : b z ≠ 0) (a c i : I) :
    D i (fun q => h q a c) z = -16*z i/(b z)^3*ident a c := by
  have h1 := (div_deriv (hasFDerivAt_const (4:ℂ) z) ((b_deriv z).pow 2) (pow_ne_zero 2 hb)).mul_const
    (ident a c)
  have h2 := D_of (fun q => h q a c) _ z i h1
  rw [h2]
  simp [bD_axis]
  field_simp
  ring

/-- Christoffel symbols of the round metric: `δ_kc f_a + δ_ka f_c − δ_ac f_k`, `f_a = −2 z_a/b`. -/
def roundGa (w : Point) (k a c : I) : ℂ :=
  ident k c*(-2*w a/b w) + ident k a*(-2*w c/b w) - ident a c*(-2*w k/b w)

theorem round_ga (w : Point) (hb : b w ≠ 0) (k a c : I) :
    sliceGa h w k a c = roundGa w k a c := by
  simp only [sliceGa,round_metric_deriv w hb,tr2,inverse,det,roundGa]
  fin_cases k <;> fin_cases a <;> fin_cases c <;> simp [h,metric,ident] <;> field_simp <;> ring

theorem roundGa_deriv (z : Point) (hb : b z ≠ 0) (i k a c : I) :
    D i (fun w => roundGa w k a c) z =
      ident k c*(-2*ident a i/b z+4*z a*z i/(b z)^2) +
      ident k a*(-2*ident c i/b z+4*z c*z i/(b z)^2) -
      ident a c*(-2*ident k i/b z+4*z k*z i/(b z)^2) := by
  have hf (a : I) := div_deriv ((coord_deriv a z).const_mul (-2)) (b_deriv z) hb
  have h1 := (((hf a).const_mul (ident k c)).add ((hf c).const_mul (ident k a))).sub
    ((hf k).const_mul (ident a c))
  have h2 := D_of (fun w => roundGa w k a c) _ z i h1
  rw [h2]
  simp [bD_axis,axis_coord]
  field_simp
  ring

/-- The unit round sphere has scalar curvature 2 in a stereographic chart. -/
theorem round_slice_scalar (z : Point) (hb : b z ≠ 0) : sliceScalar h z = 2 := by
  have hev : ∀ᶠ w in 𝓝 z, b w ≠ 0 := (b_deriv z).continuousAt.eventually_ne hb
  have hD (i k a c : I) : D i (fun q => sliceGa h q k a c) z = D i (fun q => roundGa q k a c) z := by
    have he : (fun q => sliceGa h q k a c) =ᶠ[𝓝 z] fun q => roundGa q k a c :=
      hev.mono fun w hw => round_ga w hw k a c
    unfold D; rw [he.fderiv_eq]
  simp only [sliceScalar,hD,roundGa_deriv z hb,round_ga z hb]
  simp [tr2,inverse,det,h,metric,ident,roundGa]
  field_simp
  simp only [b,t]
  ring

/-- The scalar curvature fed to the collar constraint at the initial sphere is that of the unit round sphere. -/
theorem round_scalar (north : Bool) (y : I → ℝ) :
    (prescribed north y).scalar (0,0) = 2 := by
  have ha := (prescribed_data_analytic north y).1.1
  have hdet : det (h (embed y)) ≠ 0 := by
    rw [regular_seed_determinant]
    exact pow_ne_zero _ (div_ne_zero (by norm_num) (pow_ne_zero _ (center_data y)))
  change leafScalar (freeMetric (fun z => h (shift y z)) (fun z => freeVelocity north (shift y z)))
    ((0:ℂ),(0:Point)) = 2
  rw [leafScalar_slice (freeMetric (fun z => h (shift y z)) (fun z => freeVelocity north (shift y z)))
    0 ha (by simpa only [freeMetric_zero,shift,add_zero] using hdet)]
  rw [show (fun w => freeMetric (fun z => h (shift y z)) (fun z => freeVelocity north (shift y z))
    (0,w)) = fun z => h (embed y+z) from funext fun w => freeMetric_zero _ _ w]
  rw [sliceScalar_shift,round_slice_scalar _ (by simpa only [add_zero] using center_data y)]

end Treelabs.SeedCharts
