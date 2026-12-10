import HankelProjection
import CuspArithmetic

namespace ModularTwelve
open Real Set MeasureTheory Filter
open scoped Topology FourierTransform

private theorem node_energy_weight {α t : ℝ} (ha : 2≤α) (ht : 0≤t) :
    spinVacWeight α (2*α*t^2)=radialVacuum α t := by
  have ap : 0<α := by linarith
  have conv (j : ℝ) (hj : j≤2*α) : 4*π*√((2*α*t^2)*(2*α-j))=2*(4*π*α)*t*√(1-j/(2*α)) := by
    have s : 0≤1-j/(2*α) := by rw [sub_nonneg,div_le_one (by positivity)]; exact hj
    have eq : (2*α*t^2)*(2*α-j)=(2*α*t)^2*(1-j/(2*α)) := by field_simp
    rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]; ring
  unfold spinVacWeight radialVacuum
  rw [conv 1 (by linarith),conv 2 (by linarith)]
  have zero := conv 0 (by positivity)
  simp only [sub_zero,zero_div,Real.sqrt_one,mul_one] at zero
  rw [zero,show (2:ℝ)/(2*α)=1/α by field_simp]

private theorem node_energy_hankel {α : ℝ} (ha : 0<α) (g : ℝ → ℝ) {t : ℝ} (ht : 0≤t) :
    radialHankel (4*π*α) (fun s => g (2*α*s^2)) (t:ℂ)=(spinTransform g (2*α*t^2):ℂ) := by
  let A := 4*π*α
  let G (E : ℝ) := g E*spinJ (4*π*√(E*(2*α*t^2)))
  have eq (s : ℝ) (hs : 0≤s) : 4*π*√((2*α*s^2)*(2*α*t^2))=2*A*s*t := by
    rw [show (2*α*s^2)*(2*α*t^2)=(2*α*s*t)^2 by ring,Real.sqrt_sq (by positivity)]; dsimp [A]; ring
  have realJ (u : ℝ) : radialJ (u:ℂ)=(spinJ u:ℂ) := by
    unfold radialJ spinJ
    simp_rw [←Complex.ofReal_mul,←Complex.ofReal_cos]
    rw [intervalIntegral.integral_ofReal,Complex.ofReal_div]
  have e := setIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi
    (f:=fun s : ℝ => (g (2*α*s^2):ℂ)*radialJ (((2*A*s:ℝ):ℂ)*(t:ℂ))*(s:ℂ))
    (g:=fun s : ℝ => ((s*G (2*α*s^2):ℝ):ℂ)) (fun s hs => by
      dsimp only; rw [←Complex.ofReal_mul,realJ]; dsimp [G]; rw [eq _ (le_of_lt hs)]; push_cast; ring)
  have sub := spin_energy_substitution (show 0<2*α by positivity) G
  unfold radialHankel spinTransform
  rw [e,integral_complex_ofReal]
  have norm : 2*A*(∫ s in Ioi (0:ℝ),s*G (2*α*s^2))=2*π*(∫ E in Ioi (0:ℝ),G E) := by
    rw [←sub]; dsimp [A]; ring
  exact_mod_cast norm

private theorem closed_hankel {a : ℝ} (ha : 0≤a) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : IntegrableOn (besselMass a g) (Ioi 0)) : ContinuousOn (radialHankel a g) {z : ℂ | |z.im|≤1} := by
  let K (z : ℂ) (t : ℝ) := (g t:ℂ)*radialJ (((2*a*t:ℝ):ℂ)*z)*(t:ℂ)
  have cJ : Continuous radialJ := continuous_iff_continuousAt.mpr (fun w => (radial_j_analytic w).continuousAt)
  change ContinuousOn (fun z => ((2*a:ℝ):ℂ)*(∫ t in Ioi (0:ℝ), K z t)) _
  apply continuousOn_const.mul
  refine continuousOn_of_dominated (F:=K) (bound:=besselMass a g) (μ:=volume.restrict (Ioi 0)) ?_ ?_ hi ?_
  · intro z _; apply Measurable.aestronglyMeasurable; dsimp [K]; fun_prop
  · intro z hz
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    change 0<t at ht
    dsimp only [K,besselMass]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (radial_j_strip (by have := ht.le; positivity) hz) (abs_nonneg _)) ht.le
  · exact ae_of_all _ (fun t => (show Continuous (fun z => K z t) by exact (continuous_const.mul (cJ.comp (continuous_const.mul continuous_id))).mul continuous_const).continuousOn)

/-- Inversion identifies the interior analytic continuation of the transformed seed.
Finite Bessel mass is the precise hypothesis used to reach the boundary. -/
private theorem seed_return {d : ℝ} (hd : 48≤d) :
    let α := d/24
    let h := fun t : ℝ => spinTransform (spinSeed d) (2*α*t^2)
    IntegrableOn (besselMass (4*π*α) h) (Ioi 0) →
    ∀ u : ℝ,u∈Icc 0 1 → ‖radialHankel (4*π*α) h ((u:ℂ)*Complex.I)‖≤2 := by
  dsimp only
  let α := d/24
  let h := fun t : ℝ => spinTransform (spinSeed d) (2*α*t^2)
  let G := radialHankel (4*π*α) h
  let P := fun z : ℂ => stripSeed d (z/2)
  have dp : 0<d := by linarith
  have ap : 0<α := by dsimp [α]; positivity
  have enough : 39≤d := by linarith
  obtain ⟨hc,hi⟩ := spin_seed_L1 enough
  have eqF := funext (spin_hankel_is_fourier hc.continuousOn hi)
  have Fi : Integrable (spinPlane (spinTransform (spinSeed d))) := eqF ▸ transform_seed_integrable enough
  have Fc : ContinuousOn (spinTransform (spinSeed d)) (Ici 0) :=
    (hc.continuousOn.sub ((projected_seed_continuous enough).const_mul 2)).congr (fun E _ => by dsimp [projectedSeed]; ring)
  have cc : Continuous h := Fc.comp_continuous (by fun_prop) (fun t => show 0≤2*α*t^2 by positivity)
  intro mass
  have Ga := (radial_hankel_strip (show 0≤4*π*α by positivity) cc.measurable mass).1
  have openS : IsOpen unitStrip := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have Pd : DifferentiableOn ℂ P unitStrip := (strip_seed_holomorphic enough).comp (by fun_prop)
    (fun z hz => by change |(z/(2:ℂ)).im|<1/2; simp only [Complex.div_ofNat_im,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; exact div_lt_div_of_pos_right hz (by norm_num))
  have convexS : Convex ℝ unitStrip := by
    have eq : unitStrip=Complex.im ⁻¹' Ioo (-1) 1 := Set.ext (fun z => (show |z.im|<1 ↔ -1<z.im ∧ z.im<1 from abs_lt))
    rw [eq]; exact (convex_Ioo _ _).linear_preimage Complex.imLm
  have realEq (t : ℝ) (ht : 0<t) : G (t:ℂ)=P (t:ℂ) := by
    change radialHankel (4*π*α) h (t:ℂ)=stripSeed d ((t:ℂ)/2)
    rw [show (t:ℂ)/2=((t/2:ℝ):ℂ) by push_cast; rfl,strip_seed_real enough]
    rw [node_energy_hankel ap _ ht.le,spin_hankel_inversion hc.continuousOn hi Fc Fi (by positivity)]
    unfold spinSeed
    rw [show 3*(2*α*t^2)/d=(t/2)^2 by dsimp [α]; field_simp; ring,Real.sqrt_sq (by positivity)]
  have toC : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with x hx
    simpa using (ne_of_gt hx : x≠0)
  have both := Ga.eqOn_of_preconnected_of_frequently_eq (Pd.analyticOnNhd openS) convexS.isPreconnected
    (show (0:ℂ)∈unitStrip by simp [unitStrip]) (toC.frequently ((show ∀ᶠ x : ℝ in 𝓝[>] 0,0<x from self_mem_nhdsWithin).frequently.mono realEq))
  have inner (u : ℝ) (hu : u∈Ico 0 1) : ‖G ((u:ℂ)*Complex.I)‖≤2 := by
    change ‖radialHankel (4*π*α) h _‖≤2
    rw [both (by simpa [unitStrip,abs_of_nonneg hu.1] using hu.2)]
    change ‖halfPlaneSeed d (Complex.cosh ((π:ℂ)*(((u:ℂ)*Complex.I)/2)))‖≤2
    rw [show (π:ℂ)*(((u:ℂ)*Complex.I)/2)=((π*(u/2):ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.cosh_mul_I,←Complex.ofReal_cos]
    exact imaginary_seed_bound enough ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  intro u hu
  rcases lt_or_eq_of_le hu.2 with less|eq
  · exact inner _ ⟨hu.1,less⟩
  subst u
  have closed := closed_hankel (show 0≤4*π*α by positivity) cc.measurable mass
  have T : Tendsto (fun u : ℝ => (u:ℂ)*Complex.I) (𝓝[<] 1) (𝓝[{z : ℂ | |z.im|≤1}] ((1:ℂ)*Complex.I)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Continuous (fun u : ℝ => (u:ℂ)*Complex.I) by fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with x hx
    simpa [abs_of_nonneg hx.1.le] using hx.2.le
  have C := (closed _ (by simp : ((1:ℂ)*Complex.I)∈{z : ℂ | |z.im|≤1})).tendsto.comp T
  rw [Complex.ofReal_one]
  exact le_of_tendsto C.norm (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)) (fun x hx => inner x ⟨hx.1.le,hx.2⟩))
/-- The absolute signed vacuum contribution of the Hankel transform is at most eight
whenever its Bessel mass exists.  This is evaluated in the physical energy convention. -/
theorem seed_transform_vacuum_bound {d : ℝ} (hd : 48≤d)
    (mass : IntegrableOn (besselMass (4*π*(d/24)) (fun t => spinTransform (spinSeed d) (2*(d/24)*t^2))) (Ioi 0)) :
    |(2*π)*(∫ E in Ioi (0:ℝ),spinTransform (spinSeed d) E*spinVacWeight (d/24) E)|≤8 := by
  let α := d/24
  let g := spinTransform (spinSeed d)
  let f := fun t : ℝ => g (2*α*t^2)
  let G := radialHankel (4*π*α) f
  let W := fun E => g E*spinVacWeight α E
  let V := fun t => f t*radialVacuum α t*t
  have ha : 2≤α := by dsimp [α]; linarith
  have ap : 0<α := by linarith
  have hd39 : 39≤d := by linarith
  obtain ⟨hc,_⟩ := spin_seed_L1 hd39
  have gc : ContinuousOn g (Ici 0) :=
    (hc.continuousOn.sub ((projected_seed_continuous hd39).const_mul 2)).congr (fun E _ => by dsimp [g,projectedSeed]; ring)
  have fc : Continuous f := gc.comp_continuous (by fun_prop) (fun t => show 0≤2*α*t^2 by positivity)
  have sub := spin_energy_substitution (show 0<2*α by positivity) W
  have eq := setIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi
    (f:=fun t : ℝ => t*W (2*α*t^2)) (g:=V) fun t ht => by
      dsimp [W,V,f]; rw [node_energy_weight ha (le_of_lt ht)]; ring
  rw [eq] at sub
  have val := principal_vacuum_moment ha fc mass
  have eval : (2*π)*(∫ E in Ioi (0:ℝ),W E)=(cuspVacuumEvaluation α 0 G).re := by
    rw [val,←sub]; dsimp [V]; ring
  change |(2*π)*(∫ E in Ioi (0:ℝ),W E)|≤8
  rw [eval]
  apply (Complex.abs_re_le_norm _).trans
  let u := √(1-1/(2*α))
  let v := √(1-1/α)
  have ub : u∈Icc 0 1 := ⟨sqrt_nonneg _,sqrt_le_one.2 (by linarith [one_div_pos.mpr (show 0<2*α by positivity)])⟩
  have vb : v∈Icc 0 1 := ⟨sqrt_nonneg _,sqrt_le_one.2 (by linarith [one_div_pos.mpr ap])⟩
  have b (t : ℝ) (ht : t∈Icc 0 1) : ‖G ((t:ℂ)*Complex.I)‖≤2 := seed_return hd mass t ht
  have one := b 1 ⟨zero_le_one,le_rfl⟩
  simp only [Complex.ofReal_one,one_mul] at one
  change ‖G Complex.I-((2*cos 0:ℝ):ℂ)*G ((u:ℂ)*Complex.I)+G ((v:ℂ)*Complex.I)‖≤8
  simp only [cos_zero,mul_one,Complex.ofReal_ofNat]
  apply (norm_add_le _ _).trans
  have diff := norm_sub_le (G Complex.I) ((2:ℂ)*G ((u:ℂ)*Complex.I))
  rw [norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at diff
  linarith only [diff,one,b u ub,b v vb]

/-- A sufficient unprojected signed lobe comparison in physical energy coordinates. -/
theorem seed_lobe_suffices {d : ℝ} (hd : 48≤d)
    (mass : IntegrableOn (besselMass (4*π*(d/24)) (fun t => spinTransform (spinSeed d) (2*(d/24)*t^2))) (Ioi 0))
    (hi : IntegrableOn (fun E => spinSeed d E*spinVacWeight (d/24) E) (Ioi 0))
    (ti : IntegrableOn (fun E => spinTransform (spinSeed d) E*spinVacWeight (d/24) E) (Ioi 0))
    (lobe : (∫ E in Ioi (0:ℝ),spinSeed d E*spinVacWeight (d/24) E)< -(4/π)) :
    0 < -(2*π)*(∫ E in Ioi (0:ℝ),projectedSeed d E*spinVacWeight (d/24) E) := by
  let W := spinVacWeight (d/24)
  let h := spinSeed d
  let t := spinTransform h
  have eq (E : ℝ) : projectedSeed d E*W E=(1/2:ℝ)*(h E*W E-t E*W E) := by dsimp [projectedSeed,h,t]; ring
  have lb := (abs_le.mp (seed_transform_vacuum_bound hd mass)).1
  have neg := (lt_div_iff₀ pi_pos).mp (show (∫ E in Ioi (0:ℝ),h E*W E)<(-4)/π by simpa only [neg_div] using lobe)
  change 0< -(2*π)*(∫ E in Ioi (0:ℝ),projectedSeed d E*W E)
  simp_rw [eq]
  rw [integral_const_mul,integral_sub hi ti]
  change -8 ≤ (2*π)*(∫ E in Ioi (0:ℝ),t E*W E) at lb
  linarith only [lb,neg]

end ModularTwelve

