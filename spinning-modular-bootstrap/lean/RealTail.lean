import SiteSampling
import PairMassGrid
import LogMass
import WitnessProjection

namespace ModularTwelve
open Real Set Filter MeasureTheory
open scoped Topology ENNReal

private theorem pair_ratio (t : ℝ) :
    ((1-exp (π*t))/(1+exp (π*t)))^2=limitingSitePair t := by
  unfold limitingSitePair
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht,neg_mul,exp_neg]
    have v := exp_pos (π*t)
    have eq : (1-(exp (π*t))⁻¹)/(1+(exp (π*t))⁻¹)= -((1-exp (π*t))/(1+exp (π*t))) := by
      field_simp; ring
    rw [eq,neg_sq]
  · rw [abs_of_nonpos ht,neg_mul_neg]

private theorem ratio_bounds (t : ℝ) : 0≤limitingSitePair t ∧ limitingSitePair t≤1 := by
  unfold limitingSitePair
  let z := exp (-π*|t|)
  have zp : 0<z := exp_pos _
  have z1 : z≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (abs_nonneg _))
  have v : (1-z)/(1+z)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have nn : 0≤(1-z)/(1+z) := div_nonneg (sub_nonneg.mpr z1) (by positivity)
  exact ⟨sq_nonneg _,by nlinarith only [mul_nonneg (sub_nonneg.mpr v) (show 0≤1+(1-z)/(1+z) by linarith only [nn])]⟩

/-- The real detuned product achieves the full linear zero-density exponent on the
upper side, with arbitrarily small loss at each fixed charge. -/
theorem real_product_linear_decay {d r : ℝ} (hd : 39≤d) (hr : r<π) :
    ∀ᶠ x : ℝ in atTop,(∏' n,detunedPair d x n)≤ exp (-(2*d/3)*r*x) := by
  let k := 2*d/3
  let F (x : ℝ) := pairMassStep (siteCountBelow d x:ℝ) (k*x) (fun n => -log (detunedPair d x n))
  let G (t : ℝ) := -log (limitingSitePair t)
  have dp : 0<d := by linarith
  have kp : 0<k := by dsimp [k]; positivity
  have val : (∫ t : ℝ,G t)=π := limiting_pair_log_mass
  have gi : Integrable G := by
    by_contra h; rw [integral_undef h] at val; exact pi_pos.ne val
  have gn (t : ℝ) : 0≤G t := neg_nonneg.mpr (Real.log_nonpos (ratio_bounds t).1 (ratio_bounds t).2)
  have fat := lintegral_liminf_le (u:=(atTop:Filter ℝ)) (μ:=volume) (f:=F) (fun x => pair_mass_step_measurable _ _ _)
  have gmass : ENNReal.ofReal π≤liminf (fun x => ∫⁻ t : ℝ,F x t) atTop := by
    rw [←val,ofReal_integral_eq_lintegral_ofReal gi (ae_of_all _ gn)]
    apply le_trans (lintegral_mono (fun t => ?_)) fat
    by_cases zero : limitingSitePair t=0
    · simp [G,zero]
    have p := sampled_pair_limit dp t
    rw [pair_ratio] at p
    have ret := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((Real.continuousAt_log zero).tendsto.comp p).neg)
    have eq : (fun x : ℝ => F x t) =ᶠ[atTop] (fun x => ENNReal.ofReal (-log (detunedPair d x (sampledIndex d x t)))) := by
      filter_upwards [sampled_index_valid dp t,eventually_gt_atTop (0:ℝ)] with x h hx
      exact pair_mass_step_value (mul_pos kp hx) h _
    have lim : Tendsto (fun x : ℝ => F x t) atTop (𝓝 (ENNReal.ofReal (G t))) := ret.congr' eq.symm
    exact lim.liminf_eq.ge
  have lower := eventually_lt_of_lt_liminf ((ENNReal.ofReal_lt_ofReal_iff pi_pos).2 hr |>.trans_le gmass)
  filter_upwards [lower,eventually_gt_atTop (0:ℝ)] with x h hx
  have nn (n : ℕ) : 0≤ -log (detunedPair d x n) :=
    neg_nonneg.mpr (Real.log_nonpos (detuned_pair_bounds hd x n).1.le (detuned_pair_bounds hd x n).2.1)
  have logs := detuned_log_sum hd x
  have mass := pair_mass_step_integral (D:=k*x) (siteCountBelow d x:ℝ) nn logs.1
  change (∫⁻ t : ℝ,F x t)=_ at mass
  rw [mass,logs.2] at h
  have C : r< -log (∏' n,detunedPair d x n)/(k*x) := lt_of_not_ge (fun bad => (ENNReal.ofReal_le_ofReal bad).not_gt h)
  have R := (lt_div_iff₀ (mul_pos kp hx)).mp C
  rw [←Real.exp_log (detuned_product hd x).2]
  apply exp_le_exp.mpr
  dsimp only [k] at R; linarith only [R]

/-- Every excess smaller than π is realized by the actual unprojected real seed,
over the whole physical energy half-line at each fixed charge. -/
theorem real_seed_strict_tail {d σ : ℝ} (hd : 39≤d) (hs : σ<π) :
    ∃ M : ℝ,0≤M ∧ ∀ E : ℝ,0≤E →
      |spinSeed d E|≤M*exp (-(2*π*d/3+σ)*√(3*E/d)) := by
  let k := 2*d/3
  let r := π-(π-σ)/k
  have dp : 0<d := by linarith
  have kp : 0<k := by dsimp [k]; positivity
  have rp : r<π := by dsimp [r]; linarith only [div_pos (sub_pos.mpr hs) kp]
  have rate := real_product_linear_decay hd rp
  have key (x : ℝ) : |unprojectedSeed d x|≤4*exp (-(π*x))*(∏' n,detunedPair d x n) := by
    let X := cosh (π*x)
    let Y := cosh (π*spinSite d 0)
    let D := (cosh (π*x/2))^2
    let P := ∏' n,detunedPair d x n
    have pp : 0<P := (detuned_product hd x).2
    have xy : 0<X+Y := add_pos (cosh_pos _) (cosh_pos _)
    have frac : |(X-Y)/(X+Y)|≤1 := by
      rw [abs_div,abs_of_pos xy,div_le_one xy,abs_le]
      constructor <;> linarith only [show 0<X from cosh_pos _,show 0<Y from cosh_pos _]
    have ep : exp (π*x/2) ≤ 2*cosh (π*x/2) := by rw [cosh_eq]; linarith [exp_pos (-(π*x/2))]
    have sqp := pow_le_pow_left₀ (exp_pos _).le ep 2
    have en : exp (π*x)≤4*D := by
      rw [sq (exp _),←exp_add,show π*x/2+π*x/2=π*x by ring] at sqp
      dsimp only [D]; linarith only [sqp,show (2*cosh (π*x/2))^2=4*(cosh (π*x/2))^2 by ring]
    change |((X-Y)/(X+Y))*P/D|≤4*exp (-(π*x))*P
    rw [abs_div,abs_of_pos (show 0<D from sq_pos_of_pos (cosh_pos _)),abs_mul,abs_of_pos pp,exp_neg]
    apply (div_le_iff₀ (show 0<D from sq_pos_of_pos (cosh_pos _))).2
    field_simp
    linarith only [mul_le_mul_of_nonneg_right frac (exp_pos (π*x)).le,en]
  have eq : π+k*r=2*π*d/3+σ := by dsimp [r]; field_simp; dsimp [k]; ring
  have bound : ∀ᶠ x : ℝ in atTop, |unprojectedSeed d x|≤4*exp (-(2*π*d/3+σ)*x) := by
    filter_upwards [rate] with x hx
    apply (key x).trans
    change _≤exp (-(2*d/3)*r*x) at hx
    calc
      _≤4*exp (-(π*x))*exp (-(2*d/3)*r*x) := mul_le_mul_of_nonneg_left hx (by positivity)
      _=_ := by rw [mul_assoc,←exp_add,←eq]; dsimp [k]; ring_nf
  obtain ⟨B,hB⟩ := eventually_atTop.1 bound
  let K := 2*π*d/3+σ
  have cc : Continuous (fun x : ℝ => |unprojectedSeed d x| *exp (K*x)) :=
    (unprojected_seed_continuous hd).abs.mul (by fun_prop)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=max B 0)).bddAbove_image cc.continuousOn
  refine ⟨max 4 C,(by norm_num : (0:ℝ)≤4).trans (le_max_left _ _),?_⟩
  intro E _
  let x := √(3*E/d)
  change |unprojectedSeed d x|≤max 4 C*exp (-K*x)
  rcases le_total B x with large|small
  · exact (hB x large).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · have H := hC ⟨x,⟨sqrt_nonneg _,small.trans (le_max_left _ _)⟩,rfl⟩
    rw [neg_mul,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact H.trans (le_max_right _ _)

end ModularTwelve


