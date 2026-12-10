import EdgeQuantiles
import EnvelopeKernel
import Mathlib.Analysis.Calculus.DSlope

namespace ModularTwelve
open Real Filter Set
open scoped Topology BigOperators

noncomputable def edgeScale (d : ℝ) := d^(2/3:ℝ)
noncomputable def edgeSite (n : ℕ) := (((n:ℝ)+7/4)/edgeCountCoefficient)^(2/3:ℝ)
noncomputable def edgeGap (n : ℕ) := (edgeSite (n+2)-edgeSite (n+1))/4
noncomputable def edgeFactorConstant := π*sinh (π*spinEdge)/(2*cosh (π*spinEdge))

private theorem rescaled_point {X : ℝ→ℝ} {a v : ℝ}
    (h : Tendsto (fun d => edgeScale d*(X d-a)) atTop (𝓝 v)) :
    Tendsto X atTop (𝓝 a) := by
  have sc : Tendsto edgeScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)
  have L := (h.mul (tendsto_inv_atTop_zero.comp sc)).add_const a
  simp only [mul_zero,zero_add] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d dp
  have P : edgeScale d≠0 := (rpow_pos_of_pos dp _).ne'
  change edgeScale d*(X d-a)*(edgeScale d)⁻¹+a=X d
  field_simp; ring

private theorem scaled_derivative {X f : ℝ→ℝ} {a v q : ℝ}
    (h : Tendsto (fun d => edgeScale d*(X d-a)) atTop (𝓝 v)) (df : HasDerivAt f q a) :
    Tendsto (fun d => edgeScale d*(f (X d)-f a)) atTop (𝓝 (v*q)) := by
  have H := ((continuousAt_dslope_same.mpr df.differentiableAt).tendsto.comp (rescaled_point h))
  rw [dslope_same,df.deriv] at H
  apply (h.mul H).congr
  intro d
  rw [←sub_smul_dslope f a (X d),smul_eq_mul]
  simp only [Function.comp_apply]; ring

private theorem scaled_site (n : ℕ) :
    Tendsto (fun d => edgeScale d*(spinSite d n-spinEdge)) atTop (𝓝 (edgeSite n)) :=
  fixed_edge_quantile n

private noncomputable def detuning (n : ℕ) (d : ℝ) :=
  (spinSite d (n+2)-spinSite d (n+1))/4

private theorem scaled_detuning (n : ℕ) :
    Tendsto (fun d => edgeScale d*(detuning n d-0)) atTop (𝓝 (edgeGap n)) := by
  apply (((scaled_site (n+2)).sub (scaled_site (n+1))).div_const 4).congr
  intro d; dsimp only [detuning]; ring

theorem edge_gap_pos (n : ℕ) : 0<edgeGap n := by
  have cp : 0<edgeCountCoefficient := by unfold edgeCountCoefficient edgeDensityCoefficient; positivity
  have A : (((n+1:ℕ):ℝ)+7/4)/edgeCountCoefficient < (((n+2:ℕ):ℝ)+7/4)/edgeCountCoefficient := by
    apply (div_lt_div_iff_of_pos_right cp).2; push_cast; linarith
  exact div_pos (sub_pos.mpr (rpow_lt_rpow (by positivity) A (by norm_num : (0:ℝ)<2/3))) (by norm_num)

private noncomputable def simpleEdgeFactor (d x : ℝ) :=
  (cosh (π*x)-cosh (π*spinSite d 0))/(cosh (π*x)+cosh (π*spinSite d 0))

theorem simple_edge_factor_limit {X : ℝ→ℝ} {u : ℝ}
    (x : Tendsto (fun d => edgeScale d*(X d-spinEdge)) atTop (𝓝 u)) :
    Tendsto (fun d => edgeScale d*simpleEdgeFactor d (X d)) atTop
      (𝓝 (edgeFactorConstant*(u-edgeSite 0))) := by
  let f := fun t : ℝ => cosh (π*t)
  have df : HasDerivAt f (sinh (π*spinEdge)*π) spinEdge := by
    simpa [f] using ((hasDerivAt_id spinEdge).const_mul π).cosh
  have den := (df.continuousAt.tendsto.comp (rescaled_point x)).add
    (df.continuousAt.tendsto.comp (rescaled_point (scaled_site 0)))
  have L := ((scaled_derivative x df).sub (scaled_derivative (scaled_site 0) df)).div den
    (show f spinEdge+f spinEdge≠0 by dsimp [f]; positivity)
  convert L using 1
  · funext d; dsimp [simpleEdgeFactor,Function.comp_def,f]; ring
  · congr 1; dsimp [edgeFactorConstant,f]; ring_nf

/-- A genuine detuned site, including at its zero's real abscissa. The limit
is valid for moving sampling points on every fixed scaled cell. -/
theorem paired_edge_factor_limit (n : ℕ) {X : ℝ→ℝ} {u : ℝ}
    (x : Tendsto (fun d => edgeScale d*(X d-spinEdge)) atTop (𝓝 u)) :
    Tendsto (fun d => edgeScale d^2*detunedPair d (X d) n) atTop
      (𝓝 (edgeFactorConstant^2*((u-edgeSite (n+1))^2+edgeGap n^2))) := by
  let y (d : ℝ) := spinSite d (n+1)
  let δ := detuning n
  let f := fun t : ℝ => cosh (π*t)
  let g := fun t : ℝ => sinh (π*t)
  let A := cosh (π*spinEdge)
  let S := sinh (π*spinEdge)
  have df : HasDerivAt f (S*π) spinEdge := by
    simpa [f,S] using ((hasDerivAt_id spinEdge).const_mul π).cosh
  have X0 := rescaled_point x
  have Y0 := rescaled_point (scaled_site (n+1))
  have D0 := rescaled_point (scaled_detuning n)
  have cy : Tendsto (fun d => f (y d)) atTop (𝓝 A) := df.continuousAt.tendsto.comp Y0
  have sy : Tendsto (fun d => g (y d)) atTop (𝓝 S) := (show Continuous g by unfold g; fun_prop).continuousAt.tendsto.comp Y0
  have sine : HasDerivAt (fun t : ℝ => sin (π*t)) π 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul π).sin
  have cosine : HasDerivAt (fun t : ℝ => cos (π*t)) 0 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul π).cos
  have sl := scaled_derivative (scaled_detuning n) sine
  have cl := scaled_derivative (scaled_detuning n) cosine
  simp only [mul_zero,sin_zero,cos_zero,sub_zero] at sl cl
  have A0 := ((scaled_derivative x df).sub (scaled_derivative (scaled_site (n+1)) df)).sub (cy.mul cl)
  have ar : Tendsto (fun d => edgeScale d*(f (X d)-f (y d)*cos (π*δ d))) atTop
      (𝓝 ((u-edgeSite (n+1))*(S*π))) := by
    convert A0 using 1
    · funext d; dsimp only [Function.comp_apply,y,δ]; ring
    · simp only [mul_zero,sub_zero]; congr 1; ring
  have ai := sy.mul sl
  have c0 := cosine.continuousAt.tendsto.comp D0
  have s0 := sine.continuousAt.tendsto.comp D0
  simp only [mul_zero,cos_zero,sin_zero] at c0 s0
  have dr := ((df.continuousAt.tendsto.comp X0).add (cy.mul c0)).pow 2
  have di := (sy.mul s0).pow 2
  have N := (ar.pow 2).add (ai.pow 2)
  have Den := dr.add di
  have ap : 0<A := cosh_pos _
  have L := N.div Den (by simp only [mul_one,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero];
                            change (A+A)^2≠0; positivity)
  convert L using 1
  · funext d; dsimp [detunedPair,sitePair,Function.comp_def,f,g,δ,detuning,y]; ring
  · congr 1
    dsimp only [edgeFactorConstant,A,S,f,g]
    simp only [mul_one,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
    have cp := cosh_pos (π*spinEdge)
    field_simp; ring

/-- Unpaired factor followed by the first m actual detuned pairs. -/
noncomputable def edgeBlock (m : ℕ) (d x : ℝ) :=
  simpleEdgeFactor d x * ∏ n ∈ Finset.range m,detunedPair d x n

theorem finite_edge_block_limit (m : ℕ) {X : ℝ→ℝ} {u : ℝ}
    (x : Tendsto (fun d => edgeScale d*(X d-spinEdge)) atTop (𝓝 u)) :
    Tendsto (fun d => edgeScale d^(2*m+1)*edgeBlock m d (X d)) atTop
      (𝓝 (edgeFactorConstant*(u-edgeSite 0)*
        ∏ n ∈ Finset.range m,edgeFactorConstant^2*((u-edgeSite (n+1))^2+edgeGap n^2))) := by
  induction m with
  | zero => simpa [edgeBlock] using simple_edge_factor_limit x
  | succ m ih =>
    have H := ih.mul (paired_edge_factor_limit m x)
    rw [Finset.prod_range_succ]
    convert H using 1
    · funext d
      simp only [edgeBlock,Finset.prod_range_succ]
      rw [show 2*(m+1)+1=(2*m+1)+2 by omega,pow_add]
      ring
    · congr 1; ring

private theorem at_edge : sinh (π*spinEdge)=1 := by
  rw [spinEdge,mul_div_assoc']; exact critical_slit_value.2

/-- The reflected factor stays above one half on the entire band. The direct
factor retains the square of the sine of the prescribed half-detuning. -/
theorem band_pair_floor {x y δ : ℝ} (hx : spinEdge≤x) (hy : spinEdge≤y) (hc : 0≤cos (π*δ)) :
    sin (π*δ/2)^2/2 ≤ sitePair x y δ := by
  let C := cos (π*δ)
  let A := cosh (π*(x-y))
  let B := cosh (π*(x+y))
  have cs : C≤1 := cos_le_one _
  have a : 1≤A := one_le_cosh _
  have b : 3≤B := by
    have e := (half_pos critical_slit_value.1).le
    have HH := cosh_strictMonoOn.monotoneOn (show 0≤2*(π*spinEdge) from mul_nonneg (by norm_num) (mul_nonneg pi_pos.le (show 0≤spinEdge from e)))
      (show 0≤π*(x+y) by nlinarith only [mul_nonneg pi_pos.le (add_nonneg (e.trans hx) (e.trans hy))])
      (show 2*(π*spinEdge)≤π*(x+y) by nlinarith only [mul_le_mul_of_nonneg_left hx pi_pos.le,mul_le_mul_of_nonneg_left hy pi_pos.le])
    rw [cosh_two_mul,at_edge] at HH
    have W := cosh_sq_sub_sinh_sq (π*spinEdge)
    rw [at_edge] at W
    dsimp only [B]; linarith only [HH,W]
  have direct : (1-C)/2≤translatedFactor (x-y) δ := by
    change _≤(A-C)/(A+C); rw [le_div_iff₀ (show 0<A+C by linarith only [a,hc])]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (show 0≤1+C by linarith only [hc]),sq_nonneg (1-C),cs]
  have reflected : (1:ℝ)/2≤translatedFactor (x+y) δ := by
    change _≤(B-C)/(B+C); rw [le_div_iff₀ (show 0<B+C by linarith only [b,hc])]
    linarith only [b,cs]
  have W := mul_le_mul direct reflected (by norm_num) (translated_factor_bounds _ _ hc).1
  rw [←site_pair_factorization] at W
  have V := cos_two_mul (π*δ/2)
  rw [show 2*(π*δ/2)=π*δ by ring] at V
  dsimp only [C] at W; linarith only [W,V,sin_sq_add_cos_sq (π*δ/2)]

private theorem band_detuned_floor (n : ℕ) :
    ∃ b : ℝ, 0<b ∧ ∀ᶠ d : ℝ in atTop, ∀ x : ℝ, spinEdge≤x →
      b≤edgeScale d^2*detunedPair d x n := by
  have sine : HasDerivAt (fun t : ℝ => sin (π/2*t)) (π/2) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul (π/2)).sin
  have H := scaled_derivative (scaled_detuning n) sine
  simp only [mul_zero,sin_zero,sub_zero] at H
  let b := (edgeGap n*(π/2))^2/4
  have pp := mul_pos (edge_gap_pos n) (half_pos pi_pos)
  have q : 0<b := by dsimp only [b]; positivity
  have V := (H.pow 2).eventually_const_lt (show 2*b<(edgeGap n*(π/2))^2 by dsimp [b]; linarith only [sq_pos_of_pos pp])
  refine ⟨b,q,?_⟩
  filter_upwards [V,eventually_ge_atTop (39:ℝ)] with d low hd
  intro x hx
  have dp : 0<d := by linarith
  have sp := spin_site_spacing dp (n+1)
  have up : √(3/d)≤1 := sqrt_le_one.mpr ((div_le_one dp).2 (by linarith))
  have ca : 0≤cos (π*detuning n d) := by
    apply cos_nonneg_of_mem_Icc; dsimp [detuning]; constructor
    · nlinarith only [mul_pos pi_pos sp.1,pi_pos]
    · nlinarith only [mul_le_mul_of_nonneg_left (sp.2.trans up) pi_pos.le,pi_pos]
  have W := band_pair_floor (δ:=detuning n d) hx (spin_site_spec dp (n+1)).1.le ca
  change _≤detunedPair d x n at W
  have U := mul_le_mul_of_nonneg_left W (sq_nonneg (edgeScale d))
  change 2*b<(edgeScale d*sin (π/2*detuning n d))^2 at low
  rw [show π/2*detuning n d=π*detuning n d/2 by ring] at low
  nlinarith only [low,U]

private theorem simple_floor {x d : ℝ} (dp : 0<d) (hx : spinSite d 0≤x) (upper : x≤spinEdge+1) :
    (π/(2*cosh (π*(spinEdge+1))))*(x-spinSite d 0)≤simpleEdgeFactor d x := by
  let y := spinSite d 0
  have ey : spinEdge≤y := (spin_site_spec dp 0).1.le
  have yp : 0≤y := (half_pos critical_slit_value.1).le.trans ey
  have delta : 0≤π*(x-y) := mul_nonneg pi_pos.le (sub_nonneg.mpr hx)
  have cx : cosh (π*x)≤cosh (π*(spinEdge+1)) :=
    cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le (yp.trans hx))
      (mul_nonneg pi_pos.le ((yp.trans hx).trans upper)) (mul_le_mul_of_nonneg_left upper pi_pos.le)
  have cy : cosh (π*y)≤cosh (π*x) := cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le yp)
    (mul_nonneg pi_pos.le (yp.trans hx)) (mul_le_mul_of_nonneg_left hx pi_pos.le)
  have sy : 1≤sinh (π*y) := at_edge ▸ sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left ey pi_pos.le)
  have A := mul_le_mul sy (self_le_sinh_iff.mpr delta) delta (sinh_nonneg_iff.mpr (mul_nonneg pi_pos.le yp))
  have B := mul_le_mul_of_nonneg_left (one_le_cosh (π*(x-y))) (cosh_pos (π*y)).le
  have diff : π*(x-y)≤cosh (π*x)-cosh (π*y) := by
    conv_rhs => rw [show π*x=π*y+π*(x-y) by ring,cosh_add]
    linarith only [A,B]
  change _≤(cosh (π*x)-cosh (π*y))/(cosh (π*x)+cosh (π*y))
  rw [show π/(2*cosh (π*(spinEdge+1)))*(x-y)=π*(x-y)/(2*cosh (π*(spinEdge+1))) by ring]
  exact (div_le_div_of_nonneg_left delta (add_pos (cosh_pos _) (cosh_pos _))
    (show cosh (π*x)+cosh (π*y)≤2*cosh (π*(spinEdge+1)) by linarith only [cx,cy])).trans
      (div_le_div_of_nonneg_right diff (add_pos (cosh_pos _) (cosh_pos _)).le)

/-- Uniform in the observation point, including the first simple zero. The
constant is independent of charge for every fixed finite block length. -/
theorem finite_edge_block_lower (m : ℕ) :
    ∃ b : ℝ, 0<b ∧ ∀ᶠ d : ℝ in atTop, ∀ x : ℝ, spinSite d 0≤x → x≤spinEdge+1 →
      b*(x-spinSite d 0) ≤ edgeScale d^(2*m)*edgeBlock m d x := by
  induction m with
  | zero =>
    refine ⟨π/(2*cosh (π*(spinEdge+1))),by positivity,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with d dp
    intro x hx hu; simpa [edgeBlock] using simple_floor dp hx hu
  | succ m ih =>
    obtain ⟨a,ap,A⟩ := ih
    obtain ⟨b,bp,B⟩ := band_detuned_floor m
    refine ⟨a*b,mul_pos ap bp,?_⟩
    filter_upwards [A,B,eventually_gt_atTop (0:ℝ)] with d hA hB dp
    intro x hx hu
    have K := hA x hx hu
    have nn := mul_nonneg ap.le (sub_nonneg.mpr hx)
    have P := mul_le_mul K (hB x ((spin_site_spec dp 0).1.le.trans hx)) bp.le (nn.trans K)
    dsimp only [edgeBlock] at P ⊢
    rw [Finset.prod_range_succ,show 2*(m+1)=2*m+2 by omega,pow_add]
    linarith only [P]

end ModularTwelve
