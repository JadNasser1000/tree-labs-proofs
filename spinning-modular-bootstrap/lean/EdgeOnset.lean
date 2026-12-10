import EdgeHead

namespace ModularTwelve
open Real Set Filter MeasureTheory
open scoped Topology BigOperators

private theorem cutoff_power {d C : ℝ} (dp : 0<d) (cp : 0<C) (m : ℕ) :
    exp (-(2*((m:ℝ)+7/4))*log (C/edgeScale d)) =
      edgeScale d^(2*m)*d^(7/3:ℝ)*exp (-(2*((m:ℝ)+7/4))*log C) := by
  have sp : 0<edgeScale d := rpow_pos_of_pos dp _
  rw [log_div cp.ne' sp.ne']
  rw [show -(2*((m:ℝ)+7/4))*(log C-log (edgeScale d))=
    ((2*m:ℕ):ℝ)*log (edgeScale d)+(7/3)*log d+(-(2*((m:ℝ)+7/4))*log C) by
      unfold edgeScale; rw [log_rpow dp]; push_cast; ring,
    exp_add,exp_add,exp_nat_mul,exp_log sp,show (7/3:ℝ)*log d=log d*(7/3) by ring,
    ←rpow_def_of_pos dp]

/-- Under the real-axis continuum integral evaluated in EDGE.md, the actual
Hankel projection is strictly positive throughout any fixed number of onset
cells beyond the manuscript's exact physical threshold. -/
theorem fixed_cells_projected_positive
    (green : ∀ x : ℝ, spinEdge≤x → (∫ z in Ioi (0:ℝ),continuumLoss x z)=(2*π/3)*x)
    (N : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ x : ℝ, spinSite d 0≤x → x≤spinSite d N →
      seedThreshold d≤d*x^2/3 → 0<projectedSeed d (d*x^2/3) := by
  let m := N+1
  let V := edgeSite m+1
  let C := π*V/2
  let F := exp (-(2*((m:ℝ)+7/4))*log C)
  let D := (cosh (π*(spinEdge+1)/2))^2
  let K := 3/(2*(spinEdge+1))
  have ep : 0<spinEdge := half_pos critical_slit_value.1
  have vp : 0<V := by
    dsimp [V,edgeSite]; have cp : 0<edgeCountCoefficient := by unfold edgeCountCoefficient edgeDensityCoefficient; positivity
    positivity
  have cp : 0<C := by dsimp [C]; positivity
  have fp : 0<F := exp_pos _
  have Dp : 0<D := sq_pos_of_pos (cosh_pos _)
  have kp : 0<K := by dsimp [K]; positivity
  obtain ⟨b,bp,block⟩ := finite_edge_block_lower m
  have B : 0<b*K*F := by positivity
  have L := (fixed_edge_quantile m).eventually_lt_const (show edgeSite m<V by dsimp [V]; linarith)
  have G := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).eventually_gt_atTop
    (((2/3)*transformTailConstant*D)/(b*K*F))
  have s := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).eventually_ge_atTop V
  filter_upwards [block,L,G,s,eventually_ge_atTop (39:ℝ)] with d hB hL hG hS hd
  intro x lo hi en
  have dp : 0<d := by linarith only [hd]
  have sp : 0<edgeScale d := rpow_pos_of_pos dp _
  have xe := (spin_site_spec dp 0).1.le.trans lo
  have xp := ep.trans_le xe
  have cut : x<spinSite d m := hi.trans_lt (sub_pos.mp (spin_site_spacing dp N).1)
  have width : spinSite d m-spinEdge≤V/edgeScale d := (le_div_iff₀ sp).mpr
    (by change edgeScale d*(spinSite d m-spinEdge)<V at hL; linarith only [hL])
  have xu : x≤spinEdge+1 := by
    have H : V/edgeScale d≤1 := (div_le_one sp).mpr hS
    linarith only [cut,width,H]
  let r := (2*π*d/3)*x
  let P := ∏' j,detunedPair d x (j+m)
  have W := edge_remainder_log_gain hd xe m cut width (div_pos vp sp) (green x xe)
  have logs := (summable_nat_add_iff m).2 (detuned_log_sum hd x).1
  have sl : Summable (fun j : ℕ => log (detunedPair d x (j+m))) := by simpa only [neg_neg] using logs.neg
  have pp : 0<P := by
    dsimp [P]; rw [←Real.rexp_tsum_eq_tprod (fun j => (detuned_pair_bounds hd x (j+m)).1) sl]; positivity
  have pre : edgeScale d^(2*m)*d^(7/3:ℝ)*F*exp (-r)≤P := by
    have E := cutoff_power dp cp m
    change exp _=edgeScale d^(2*m)*d^(7/3:ℝ)*F at E
    rw [←E,←exp_add,←exp_log pp,exp_le_exp]
    rw [show π*(V/edgeScale d)/2=C/edgeScale d by dsimp [C]; ring] at W
    change -log P≤r+2*((m:ℝ)+7/4)*log (C/edgeScale d) at W
    linarith only [W]
  have offset : K≤d*(x-spinSite d 0) := by
    let y := spinSite d 0
    change d*y^2/3+1≤d*x^2/3 at en
    have H : x+y≤2*(spinEdge+1) := by linarith only [lo,xu]
    have S := mul_le_mul_of_nonneg_left H (mul_nonneg dp.le (sub_nonneg.mpr lo))
    apply (div_le_iff₀ (show 0<2*(spinEdge+1) by positivity)).2
    dsimp only [y] at en H S
    nlinarith only [en,S]
  have E := hB x lo xu
  have N0 := mul_nonneg bp.le (sub_nonneg.mpr lo)
  have bn : 0≤edgeBlock m d x := nonneg_of_mul_nonneg_right (N0.trans E) (pow_pos sp _)
  have Z := mul_le_mul_of_nonneg_left pre bn
  have J := mul_le_mul_of_nonneg_right E (show 0≤d^(7/3:ℝ)*F*exp (-r) by positivity)
  have dpow : d^(7/3:ℝ)=d*(d*d^(1/3:ℝ)) := by
    rw [show (7/3:ℝ)=1+(1+1/3) by norm_num,rpow_add dp,rpow_add dp,rpow_one]
  have JJ : b*K*d*d^(1/3:ℝ)*F*exp (-r) ≤ fullRealProduct d x := by
    rw [full_product_split d x m hd]
    change _≤edgeBlock m d x*P
    have S := mul_le_mul_of_nonneg_right offset (show 0≤b*d*d^(1/3:ℝ)*F*exp (-r) by positivity)
    rw [dpow] at J Z
    nlinarith only [S,J,Z]
  have margin := (div_lt_iff₀ B).mp hG
  have ec := exp_pos (-r)
  have S := mul_lt_mul_of_pos_right margin (mul_pos dp ec)
  have R : ((2*d/3)*transformTailConstant*exp (-r))*D < fullRealProduct d x := by
    apply lt_of_lt_of_le _ JJ
    linarith only [S]
  let Dc := (cosh (π*x/2))^2
  have posc : 0<Dc := sq_pos_of_pos (cosh_pos _)
  have DC : Dc≤D := pow_le_pow_left₀ (cosh_pos _).le
    (cosh_strictMonoOn.monotoneOn (by positivity : 0≤π*x/2)
      (by positivity : 0≤π*(spinEdge+1)/2) (by nlinarith only [mul_le_mul_of_nonneg_left xu pi_pos.le])) 2
  have ret := seed_hankel_critical_decay hd xp.le
  rw [neg_mul] at ret
  have c0 : 0≤(2*d/3)*transformTailConstant*exp (-r) := (abs_nonneg _).trans ret
  have comparison := (mul_le_mul_of_nonneg_left DC c0).trans_lt R
  have rx : √(3*(d*x^2/3)/d)=x := by rw [show 3*(d*x^2/3)/d=x^2 by field_simp, sqrt_sq xp.le]
  have eq : spinSeed d (d*x^2/3)=fullRealProduct d x/Dc := by unfold spinSeed; rw [rx]; rfl
  have seed := (lt_div_iff₀ posc).mpr comparison
  rw [←eq] at seed
  have gt := ((le_abs_self _).trans ret).trans_lt seed
  unfold projectedSeed; linarith only [gt]

end ModularTwelve
