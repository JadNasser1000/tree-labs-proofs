import TrialReal
import CuspPrincipalWeight

namespace ModularTwelve.Cut
open Real Set MeasureTheory Filter
open scoped Topology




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

theorem bessel_lower_exponential {k : ℝ} (hk : k<1) :
    ∃ B : ℝ,0<B ∧ ∀ v : ℝ,0≤v → B*exp (k*v)≤radialI v := by
  have H := ((continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).eventually_const_lt (show k<cos 0 by simpa using hk)
  obtain ⟨b,hb,cb⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0,a∈Ioo 0 π from Ioo_mem_nhdsGT pi_pos).and H).exists
  refine ⟨b/(2*π),div_pos hb.1 (by positivity),?_⟩
  intro v vp
  let f := fun θ : ℝ => exp (v*cos θ)
  have fc : Continuous f := by dsimp [f]; fun_prop
  have L := intervalIntegral.integral_mono_on (μ:=volume) hb.1.le (intervalIntegrable_const (c:=exp (k*v))) (fc.intervalIntegrable 0 b)
    (fun θ ht => exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (cb.le.trans (cos_le_cos_of_nonneg_of_le_pi ht.1 hb.2.le ht.2)) vp] : k*v≤v*cos θ))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at L
  have endp : b≤2*π := by linarith only [hb.2,pi_pos]
  have tail := intervalIntegral.integral_nonneg (μ:=volume) endp (fun θ _ => (exp_pos (v*cos θ)).le)
  have add := intervalIntegral.integral_add_adjacent_intervals (fc.intervalIntegrable (μ:=volume) 0 b) (fc.intervalIntegrable b (2*π))
  unfold radialI; rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right (by positivity : 0<2*π)).mpr
  linarith only [L,tail,add]

noncomputable def trialWeight (P : Profile) (u d x : ℝ) :=
  spinVacWeight (target P u d/24) (energyScale u d*x^2)

private theorem radial_parameters (P : Profile) {u d x : ℝ} (up : 0<u) (dp : 0<d) (rp : 0<P.ratio) :
    energyScale u d*x^2=2*(target P u d/24)*(2*u/P.ratio*x)^2 := by
  unfold energyScale target; field_simp; ring

private theorem cardy_argument (P : Profile) {u d x : ℝ} (up : 0<u) (dp : 0<d) (rp : 0<P.ratio) (xp : 0≤x) :
    4*π*√((energyScale u d*x^2)*(2*(target P u d/24)))=(rate-P.gamma)*d*x := by
  rw [←ratio_identity]
  have e : (energyScale u d*x^2)*(2*(target P u d/24))=(P.ratio*d*x/6)^2 := by
    unfold energyScale target; field_simp; ring
  rw [e,sqrt_sq (by positivity)]; dsimp only [rate]; ring

theorem physical_weight_bounds (P : Profile) {u d x : ℝ} (up : 0<u) (dp : 0<d)
    (rp : 0<P.ratio) (hp : 48≤target P u d) (xp : 0≤x) :
    0≤trialWeight P u d x ∧ trialWeight P u d x≤4*exp ((rate-P.gamma)*d*x) := by
  let α := target P u d/24
  let E := energyScale u d*x^2
  let v := 4*π*√(E*(2*α))
  have ha : 2≤α := by dsimp [α]; linarith only [hp]
  have ep : 0≤E := by dsimp [E,energyScale]; positivity
  constructor
  · change 0≤spinVacWeight α E; rw [show E=2*α*(2*u/P.ratio*x)^2 from radial_parameters P up dp rp,
      node_energy_weight ha (by positivity)]; exact spin_vac_weight_nonneg ha (by positivity)
  · rw [←cardy_argument P up dp rp xp]
    change spinVacWeight α E≤4*exp v
    have cb (i : ℝ) (hi : 0 ≤ i) : radialI (4*π*√(E*(2*α-i)))≤exp v := by
      apply (radial_i_bounds (show 0≤4*π*√(E*(2*α-i)) by positivity)).2.trans
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_self _ hi) ep)) (by positivity))
    have one := (radial_i_bounds (show 0≤v by dsimp [v]; positivity)).2
    have middle := (radial_i_bounds (show 0≤4*π*√(E*(2*α-1)) by positivity)).1
    unfold spinVacWeight; linarith only [one,middle,cb 2 (by norm_num),exp_pos v]

/-- A uniform lower bound for the signed physical vacuum weight over the chosen
negative interval. It retains the exponential rate required for domination. -/
theorem interval_weight_lower (P : Profile) {u : ℝ} (up : 0<u) (rp : 0<P.ratio) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ d : ℝ in atTop,∀ x : ℝ,x∈Icc P.lo P.hi →
      C/d^4*exp ((rate-2*P.gamma)*d*x)≤trialWeight P u d x := by
  let B := 4*π*(P.ratio^2/u/24)
  have bp : 0<B := by dsimp [B]; positivity
  let k := (rate-2*P.gamma)/(rate-P.gamma)
  have ap : 0<rate-P.gamma := ratio_identity P ▸ mul_pos rate_pos rp
  have kl : k<1 := (div_lt_one ap).mpr (by linarith only [P.gap])
  obtain ⟨K,kp,L⟩ := bessel_lower_exponential kl
  let C := K/(8192*π*B^4)
  have cp : 0<C := by dsimp [C]; positivity
  have lo := (show 0<spinEdge from half_pos critical_slit_value.1).trans P.edge_lt
  have s0 : 0<2*u/P.ratio*P.lo := by positivity
  refine ⟨C,cp,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (48*u/P.ratio^2),
    eventually_ge_atTop (1/(B*(2*u/P.ratio*P.lo)))] with d dp large del
  intro x xx
  let α := target P u d/24
  let t := 2*u/P.ratio*x
  have tp : 0≤t := mul_nonneg (by positivity) (lo.le.trans xx.1)
  have ha : 2≤α := by
    have H := (div_le_iff₀ (sq_pos_of_pos rp)).mp large
    change 2≤(P.ratio^2*d/u)/24; apply (le_div_iff₀ (by norm_num)).mpr
    apply (le_div_iff₀ up).mpr; linarith only [H]
  have val : 4*π*α=B*d := by dsimp [α,target,B]; ring
  have b1 : 1/(4*π*α)≤t := by
    rw [val]; apply (div_le_iff₀ (mul_pos bp dp)).mpr
    have j := (div_le_iff₀ (mul_pos bp s0)).mp del
    have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xx.1 (by positivity : 0≤2*u/P.ratio)) (mul_pos bp dp).le
    dsimp only [t]; linarith only [j,w,show d*(B*(2*u/P.ratio*P.lo))=2*u/P.ratio*P.lo*(B*d) by ring]
  have rm := principal_bessel_comparison ha b1
  have weight : trialWeight P u d x=radialVacuum α t := by
    unfold trialWeight; rw [radial_parameters P up dp rp,node_energy_weight ha tp]
  have vv : 2*(4*π*α)*t=(rate-P.gamma)*d*x := by
    rw [←ratio_identity]; dsimp [t,α,target,rate]; field_simp; ring
  have kx : k*((rate-P.gamma)*d*x)=(rate-2*P.gamma)*d*x := by dsimp [k]; field_simp
  have J := L ((rate-P.gamma)*d*x) (mul_nonneg (mul_pos ap dp).le (lo.le.trans xx.1))
  rw [kx] at J
  change radialI (2*(4*π*α)*t)≤(8192*π*(4*π*α)^4)*radialVacuum α t at rm
  rw [vv,val,←weight] at rm
  have H := J.trans rm
  change K/(8192*π*B^4)/d^4*exp ((rate-2*P.gamma)*d*x)≤_
  rw [div_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [H,show (8192*π*(B*d)^4)*trialWeight P u d x=trialWeight P u d x*(8192*π*B^4*d^4) by ring]

end ModularTwelve.Cut
