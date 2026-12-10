import Atlas

/-! Values and first derivatives of the chart fields at the points
`cen y` of the initial two-sphere `{t = 0, s = 0}`. -/
noncomputable section
namespace Treelabs.SphereData
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.SeedSignature Treelabs.SeedGeometry Treelabs.Curvature
open Treelabs.SeedCharts Treelabs.SeedTime Treelabs.RealTime Treelabs.EvolutionProgram
open Treelabs.TimeEvolution Treelabs.PlaneField Treelabs.Atlas Filter
open Treelabs.RealChart (axisR)
open scoped Topology
set_option maxHeartbeats 2000000

/-- The complex development centered at the sphere point with stereographic coordinate `y`. -/
abbrev dev (n : Bool) (y : I → ℝ) := solution (-3) (initial n y)

theorem dev_analytic (n : Bool) (y : I → ℝ) (s : Slot) : AnalyticAt ℂ (dev n y s) 0 :=
  joint_time_analytic (-3) _ (initial_analytic n y) s

theorem dev_initial (n : Bool) (y : I → ℝ) (s : Slot) (x : X) : dev n y s (0,x) = initial n y s x :=
  (solution_equations (-3) (initial n y) (initial_analytic n y)).1 s x

/-- The chart field at a sphere point is the initial datum at the chart center. -/
theorem st_cen (n : Bool) (y : I → ℝ) (s : Slot) : st n s (cen y) = initial n y s 0 := by
  have h := st_shift n y s 0
  rw [add_zero,map_zero] at h
  exact h.trans (dev_initial n y s 0)

theorem include_time : includeReal (axisR 0) = dt := by
  apply Prod.ext
  · simp [includeReal,axisR,dt]
  · simp [includeReal,axisR,dt]

theorem include_space (j : Axis) : includeReal (axisR j.succ) = sp j := by
  apply Prod.ext
  · simp [includeReal,axisR,sp]
  · funext i
    by_cases h : i=j <;> simp [includeReal,axisR,sp,liftSpace,Treelabs.TimeChart.axis,Pi.single_apply,h]

/-- A coordinate partial of the real chart field at a sphere point is the complex
directional derivative of the development at its center. -/
theorem pd_cen (n : Bool) (y : I → ℝ) (s : Slot) (i : Index) :
    pd i (st n s) (cen y) = fderiv ℂ (dev n y s) 0 (includeReal (axisR i)) := by
  have hF := (dev_analytic n y s).differentiableAt.hasFDerivAt
  have hF' : HasFDerivAt (dev n y s) ((fderiv ℂ (dev n y s) 0).restrictScalars ℝ) (includeReal 0) := by
    rw [map_zero]; exact hF.restrictScalars ℝ
  have hc := hF'.comp (0:RealEvent) includeReal.hasFDerivAt
  have e : (fun q => st n s (cen y+q)) = dev n y s ∘ includeReal := funext (st_shift n y s)
  have h1 : fderiv ℝ (fun q => st n s (cen y+q)) 0 = fderiv ℝ (st n s) (cen y+0) :=
    fderiv_comp_add_left (𝕜 := ℝ) (f := st n s) (x := (0:RealEvent)) (cen y)
  rw [add_zero] at h1
  change fderiv ℝ (st n s) (cen y) (axisR i) = _
  rw [← h1,e,hc.fderiv]; rfl

/-- Time derivative: `∂ₜ g = 2K`. -/
theorem pd_time_metric (n : Bool) (y : I → ℝ) (i j : Axis) :
    pd 0 (st n (.metric i j)) (cen y) = 2*st n (.second i j) (cen y) := by
  rw [pd_cen,include_time,st_cen]
  have he := (solution_equations (-3) (initial n y) (initial_analytic n y)).2.self_of_nhds
  have h := he.2 (.metric i j)
  change fderiv ℂ (dev n y (.metric i j)) 0 dt = _
  rw [show fderiv ℂ (dev n y (.metric i j)) 0 dt = time (dev n y (.metric i j)) 0 from rfl,h]
  change (2:ℝ)*dev n y (.second i j) (0,0) = _
  rw [dev_initial]; norm_num

/-- Spatial derivatives at the sphere are derivatives of the initial data. -/
theorem pd_space (n : Bool) (y : I → ℝ) (s : Slot) (j : Axis) :
    pd j.succ (st n s) (cen y) = fderiv ℂ (initial n y s) 0 (Treelabs.TimeChart.axis j) := by
  rw [pd_cen,include_space]
  have h := space_line (0:Event) j (dev_analytic n y s)
  have e : (fun z => dev n y s ((0:Event).1,z)) = initial n y s := funext (dev_initial n y s)
  rw [e] at h
  exact h

/-! ### Initial data at the chart center -/
theorem slice_zero (n : Bool) (y : I → ℝ) (s : Treelabs.CollarProgram.Slot) :
    slice n y s 0 = seedCorner n y s 0 := by
  have hh (d : Treelabs.CollarProgram.Background) (v : Treelabs.CollarProgram.Slot → Treelabs.Nagumo.Field)
      (z : Treelabs.Nagumo.Point) (i : Treelabs.CollarProgram.Slot) :
      Treelabs.Cauchy.canonical d v 0 i z = v i z := by
    simp [Treelabs.Cauchy.canonical,Treelabs.Cauchy.total,zero_pow_eq,Treelabs.Cauchy.series,Treelabs.Cauchy.formal]
  change Treelabs.Cauchy.canonical _ _ ((0:X) 0) s (angularMap 0) = _
  rw [map_zero]; exact hh _ _ _ _

theorem metric2_zero (n : Bool) (y : I → ℝ) : metric2 n y 0 = h (embed y) := by
  funext a b
  have hZ : slice n y .z 0 = 1 := slice_zero n y .z
  simp only [metric2,hZ,one_mul,prescribed,background,map_zero]
  change freeMetric _ _ ((0:ℂ),0) a b = _
  rw [freeMetric_zero]; simp only [shift,add_zero]

theorem inv2_zero (n : Bool) (y : I → ℝ) : inv2 n y 0 = inverse (h (embed y)) := by
  funext a b
  have hV : slice n y .v 0 = 1 := slice_zero n y .v
  simp only [inv2,hV,one_mul,prescribed,background,map_zero]
  change inverse (freeMetric _ _ ((0:ℂ),0)) a b = _
  rw [freeMetric_zero]; simp only [shift,add_zero]

theorem tangentK_zero (n : Bool) (y : I → ℝ) (a b : I) : tangentK n y 0 a b = 0 := by
  have hτ : slice n y .tau 0 = 0 := by
    rw [slice_zero]; simp [seedCorner,trace,prod2,tr2,extrinsic_zero]
  have hT (c d : I) : (prescribed n y).tangential c d 0 = 0 := by
    simp [prescribed,background,extrinsic_zero]
  simp [tangentK,hτ,hT,tr2]

theorem vol_zero (n : Bool) (y : I → ℝ) : vol n y 0 = 4/(b (embed y))^2 := by
  have hZ : slice n y .z 0 = 1 := slice_zero n y .z
  simp [vol,hZ,shift]

theorem vol_ne (n : Bool) (y : I → ℝ) : vol n y 0 ≠ 0 := by
  rw [vol_zero]; exact div_ne_zero (by norm_num) (pow_ne_zero _ (center_data y))

/-! ### The fields on the sphere -/
/-- Induced metric: the unit round sphere. -/
theorem metric_angular (n : Bool) (y : I → ℝ) (a c : I) :
    st n (.metric a.succ c.succ) (cen y) = h (embed y) a c := by
  rw [st_cen]; change metric2 n y 0 a c = _; rw [metric2_zero]
theorem inv_angular (n : Bool) (y : I → ℝ) (a c : I) :
    st n (.inv a.succ c.succ) (cen y) = inverse (h (embed y)) a c := by
  rw [st_cen]; change inv2 n y 0 a c = _; rw [inv2_zero]
theorem inv_radial (n : Bool) (y : I → ℝ) : st n (.inv 0 0) (cen y) = 1 := by rw [st_cen]; rfl
theorem inv_mixed (n : Bool) (y : I → ℝ) (a : I) :
    st n (.inv 0 a.succ) (cen y) = 0 ∧ st n (.inv a.succ 0) (cen y) = 0 := by
  rw [st_cen,st_cen]; exact ⟨rfl,rfl⟩
theorem metric_radial_cen (n : Bool) (y : I → ℝ) : st n (.metric 0 0) (cen y) = 1 := by rw [st_cen]; rfl
theorem metric_mixed (n : Bool) (y : I → ℝ) (a : I) :
    st n (.metric 0 a.succ) (cen y) = 0 ∧ st n (.metric a.succ 0) (cen y) = 0 := by
  rw [st_cen,st_cen]; exact ⟨rfl,rfl⟩

/-- Time symmetry at the sphere: the whole second fundamental form of the slice vanishes there. -/
theorem second_cen (n : Bool) (y : I → ℝ) (i j : Axis) : st n (.second i j) (cen y) = 0 := by
  rw [st_cen]
  have hw (a : I) : slice n y (.w a) 0 = 0 := by rw [slice_zero]; rfl
  change block 0 (fun a => slice n y (.w a) 0) (tangentK n y 0) i j = 0
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases rfl (fun c => ?_) j; exact hw c
  · refine Fin.cases (hw a) (fun c => ?_) j; exact tangentK_zero n y a c

theorem volume_cen (n : Bool) (y : I → ℝ) :
    st n .volume (cen y) = 4/(b (embed y))^2 ∧ st n .invVolume (cen y) = (4/(b (embed y))^2)⁻¹ := by
  rw [st_cen,st_cen]
  exact ⟨vol_zero n y,by change (vol n y 0)⁻¹ = _; rw [vol_zero]⟩

/-- Densitized electric flux `√h E^i`: purely radial, with normal component 2. -/
theorem electric_cen (n : Bool) (y : I → ℝ) :
    st n (.electric 0) (cen y) = 4/(b (embed y))^2*2 ∧ ∀ a : I, st n (.electric a.succ) (cen y) = 0 := by
  constructor
  · rw [st_cen]
    have he : slice n y .e 0 = 2 := by rw [slice_zero]; rfl
    change (if (0:Axis)=0 then vol n y 0*slice n y .e 0 else 0) = _
    simp only [↓reduceIte,vol_zero,he]
  · intro a; rw [st_cen]
    change (if a.succ=(0:Axis) then vol n y 0*slice n y .e 0 else 0) = 0
    simp [Fin.succ_ne_zero]

theorem magnetic_cen (n : Bool) (y : I → ℝ) (i j : Axis) : st n (.magnetic i j) (cen y) = 0 := by
  rw [st_cen]
  have hb : slice n y .b 0 = 0 := by rw [slice_zero]; rfl
  simp [initial,hb]

/-! ### First derivatives of the metric on the sphere -/
theorem pd_time_cen (n : Bool) (y : I → ℝ) (i j : Axis) : pd 0 (st n (.metric i j)) (cen y) = 0 := by
  rw [pd_time_metric,second_cen,mul_zero]

/-- Along the slice `g_ss ≡ 1`, so its spatial derivatives vanish. -/
theorem pd_space_radial (n : Bool) (y : I → ℝ) (j : Axis) :
    pd j.succ (st n (.metric 0 0)) (cen y) = 0 := by
  rw [pd_space]
  have h : initial n y (.metric 0 0) = fun _ => 1 := rfl
  rw [h]; simp

/-- Along the slice `g_sA ≡ 0`, so its spatial derivatives vanish. -/
theorem pd_space_mixed (n : Bool) (y : I → ℝ) (j : Axis) (a : I) :
    pd j.succ (st n (.metric 0 a.succ)) (cen y) = 0 ∧ pd j.succ (st n (.metric a.succ 0)) (cen y) = 0 := by
  rw [pd_space,pd_space]
  have h1 : initial n y (.metric 0 a.succ) = fun _ => 0 := rfl
  have h2 : initial n y (.metric a.succ 0) = fun _ => 0 := rfl
  rw [h1,h2]; simp

/-- The radial derivative of the angular metric on the sphere is twice the
second fundamental form of the sphere in the slice. -/
theorem pd_radial_angular (n : Bool) (y : I → ℝ) (a c : I) :
    pd 1 (st n (.metric a.succ c.succ)) (cen y) = 2*areaSecond n (embed y) a c := by
  have e := pd_space n y (.metric a.succ c.succ) 0
  change pd 1 (st n (.metric a.succ c.succ)) (cen y) = _ at e
  rw [e]
  let f : X → ℂ := initial n y (.metric a.succ c.succ)
  have hf : DifferentiableAt ℂ f 0 := (initial_analytic n y (.metric a.succ c.succ)).differentiableAt
  let L : ℂ → X := fun s => s • Treelabs.TimeChart.axis 0
  have hL : HasDerivAt L (Treelabs.TimeChart.axis 0) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).smul_const (Treelabs.TimeChart.axis 0)
  have hf0 : HasFDerivAt f (fderiv ℂ f 0) (L 0) := by
    have : L 0 = 0 := by simp [L]
    rw [this]; exact hf.hasFDerivAt
  have hc : HasDerivAt (f ∘ L) (fderiv ℂ f 0 (Treelabs.TimeChart.axis 0)) 0 := hf0.comp_hasDerivAt 0 hL
  have jet := (Treelabs.SeedCharts.seed_metric_initial_jet n y a c).2
  refine hc.unique (jet.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  have h0 : (L s) 0 = s := by simp [L,Treelabs.TimeChart.axis]
  have hA : angularMap (L s) = 0 := by
    funext i; simp [L,angularMap,Treelabs.TimeChart.axis]
  change slice n y .z (L s) * (prescribed n y).metric a c (cylinderMap (L s)) = _
  have hcyl : cylinderMap (L s) = (s,0) := Prod.ext h0 hA
  rw [hcyl]
  change Treelabs.Cauchy.canonical _ _ ((L s) 0) .z (angularMap (L s)) * _ = _
  rw [h0,hA]
  change _ * freeMetric (fun z => h (shift y z)) (fun z => freeVelocity n (shift y z)) (s,0) a c = _
  simp only [freeMetric,shift,add_zero]
end Treelabs.SphereData
