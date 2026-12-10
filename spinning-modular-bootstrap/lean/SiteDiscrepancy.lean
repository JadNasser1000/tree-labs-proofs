import WitnessSites

namespace ModularTwelve
open Real Set MeasureTheory Filter
open scoped Topology

private theorem edge_value : sinh (π*spinEdge)=1 := by
  rw [spinEdge,mul_div_assoc']; exact critical_slit_value.2

private theorem edge_cont : Continuous edgeInverse := by
  exact (continuousOn_arcosh.comp_continuous (f:=fun x : ℝ => max 1 (sinh (π*x)))
    (by fun_prop) (fun x => show 1≤max 1 (sinh (π*x)) from le_max_left _ _)).div_const π

private theorem edge_inverse_bounds {x : ℝ} (hx : spinEdge≤x) :
    x-spinEdge≤edgeInverse x ∧ edgeInverse x≤x := by
  have e0 : 0<spinEdge := half_pos critical_slit_value.1
  have one : 1≤sinh (π*x) := edge_value ▸ sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hx pi_pos.le)
  have h := Real.arcosh_nonneg one
  have pos : 0≤π*x := mul_nonneg pi_pos.le (e0.le.trans hx)
  have dif : 0≤π*(x-spinEdge) := mul_nonneg pi_pos.le (sub_nonneg.mpr hx)
  have H : cosh (π*(x-spinEdge))≤sinh (π*x) := by
    rw [show π*x=π*spinEdge+π*(x-spinEdge) by ring,sinh_add,edge_value,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (cosh_pos _).le (sinh_nonneg_iff.mpr dif))
  have U : sinh (π*x)≤cosh (π*x) := by
    have k := exp_pos (-(π*x))
    rw [sinh_eq,cosh_eq]; linarith
  simp only [edgeInverse,max_eq_right one]
  constructor
  · apply (le_div_iff₀ pi_pos).2
    rw [mul_comm]
    exact (cosh_strictMonoOn.le_iff_le dif h).1 (by rwa [cosh_arcosh one])
  · apply (div_le_iff₀ pi_pos).2
    rw [mul_comm x π]
    exact (cosh_strictMonoOn.le_iff_le h pos).1 (by rwa [cosh_arcosh one])

private theorem count_integrand_cont : Continuous (fun x : ℝ => (2/3:ℝ)*edgeInverse x) :=
  edge_cont.const_mul _


/-- Number of prescribed positive sites at or below x. The quantile indexing starts at zero. -/
noncomputable def siteCountBelow (d x : ℝ) : ℕ :=
  if 7/4≤d*spinCount x then ⌊d*spinCount x-7/4⌋₊+1 else 0

private theorem order_count : StrictMonoOn spinCount (Ici spinEdge) := by
  intro x hx y _ lt
  have H := (spin_count_increment hx lt.le).1
  linarith only [H,sq_pos_of_pos (sub_pos.mpr lt)]

theorem site_index_below {d x : ℝ} (hd : 0<d) (hx : spinEdge≤x) (n : ℕ) :
    n<siteCountBelow d x ↔ spinSite d n≤x := by
  have spec := spin_site_spec hd n
  have equiv : spinSite d n≤x ↔ (n:ℝ)+7/4≤d*spinCount x := by
    rw [←order_count.le_iff_le spec.1.le hx,spec.2,div_le_iff₀ hd,mul_comm]
  rw [equiv,siteCountBelow]
  split_ifs with H
  · rw [Nat.lt_succ_iff,Nat.le_floor_iff (sub_nonneg.mpr H)]
    constructor <;> intro h <;> linarith only [h]
  · simp only [Nat.not_lt_zero,false_iff]
    have nn : (0:ℝ)≤n := by positivity
    linarith

private theorem residual {d x : ℝ} (h : 7/4≤d*spinCount x) :
    -7/4 < (siteCountBelow d x:ℝ)-d*spinCount x ∧ (siteCountBelow d x:ℝ)-d*spinCount x≤ -3/4 := by
  simp only [siteCountBelow,ite_eq_left h,Nat.cast_add,Nat.cast_one]
  have lo := Nat.floor_le (sub_nonneg.mpr h)
  have up := Nat.lt_floor_add_one (d*spinCount x-7/4)
  constructor <;> linarith

/-- In every interval beyond the first site the number of sites differs from
the integrated zero law by strictly less than one. -/
theorem site_interval_discrepancy {d a b : ℝ} (hd : 0<d) (ha : spinSite d 0≤a) (hab : a≤b) :
    |((siteCountBelow d b:ℝ)-(siteCountBelow d a:ℝ))-d*(spinCount b-spinCount a)|<1 := by
  have spec := spin_site_spec hd 0
  have first : 7/4=d*spinCount (spinSite d 0) := by rw [spec.2,Nat.cast_zero,zero_add]; field_simp
  have A : 7/4≤d*spinCount a := first ▸ mul_le_mul_of_nonneg_left (order_count.monotoneOn spec.1.le (spec.1.le.trans ha) ha) hd.le
  have B := A.trans (mul_le_mul_of_nonneg_left (order_count.monotoneOn (spec.1.le.trans ha) (spec.1.le.trans (ha.trans hab)) hab) hd.le)
  exact abs_lt.mpr ⟨by linarith only [(residual A).2,(residual B).1],by linarith only [(residual A).1,(residual B).2]⟩

/-- Two-sided local density on a real-axis interval of any width. -/
theorem site_interval_density {a b : ℝ} (ha : spinEdge≤a) (hab : a≤b) :
    (2/3:ℝ)*(a-spinEdge)*(b-a)≤spinCount b-spinCount a ∧
    spinCount b-spinCount a≤(2/3:ℝ)*b*(b-a) := by
  have ii := count_integrand_cont.intervalIntegrable (μ:=volume)
  have H := intervalIntegral.integral_add_adjacent_intervals (ii spinEdge a) (ii a b)
  have eq : spinCount b-spinCount a=(∫ z in a..b,(2/3:ℝ)*edgeInverse z) := by
    unfold spinCount; linarith only [H]
  rw [eq]
  have L := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c:=(2/3:ℝ)*(a-spinEdge))) (ii a b)
    (fun z hz => by linarith only [(edge_inverse_bounds (ha.trans hz.1)).1,hz.1])
  have U := intervalIntegral.integral_mono_on hab (ii a b) (intervalIntegrable_const (c:=(2/3:ℝ)*b))
    (fun z hz => by linarith only [(edge_inverse_bounds (ha.trans hz.1)).2,hz.2])
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at L U
  exact ⟨L,U⟩

/-- Large-site detuning shrinks at least inversely with distance from the edge. -/
theorem local_site_spacing {d : ℝ} (hd : 0<d) (n : ℕ) :
    d*(spinSite d n-spinEdge)*(spinSite d (n+1)-spinSite d n)≤3/2 := by
  have a := spin_site_spec hd n
  have b := spin_site_spec hd (n+1)
  have l := (site_interval_density a.1.le (le_of_lt (sub_pos.mp (spin_site_spacing hd n).1))).1
  rw [a.2,b.2,Nat.cast_add,Nat.cast_one] at l
  have h := mul_le_mul_of_nonneg_left l hd.le
  field_simp at h
  nlinarith only [h]

/-- At fixed charge, the translated counting measures divided by x converge on
every bounded interval to the constant density 2d/3. -/
theorem translated_count_limit {d : ℝ} (hd : 0<d) {a b : ℝ} (ab : a≤b) :
    Tendsto (fun x : ℝ => ((siteCountBelow d (x+b):ℝ)-(siteCountBelow d (x+a):ℝ))/x)
      atTop (𝓝 ((2*d/3)*(b-a))) := by
  let k := (2*d/3)*(b-a)
  let lo := k*(a-spinEdge)-1
  let hi := k*b+1
  have lim (v : ℝ) : Tendsto (fun x : ℝ => k+v/x) atTop (𝓝 k) := by
    simpa only [div_eq_mul_inv,add_zero,mul_zero] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul v)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim lo) (lim hi)
  all_goals
    filter_upwards [eventually_ge_atTop (spinSite d 0-a), eventually_gt_atTop (0:ℝ)] with x large xp
    have ge : spinSite d 0≤x+a := by linarith only [large]
    have h := abs_lt.mp (site_interval_discrepancy hd ge (add_le_add_right ab x))
    have t := site_interval_density ((spin_site_spec hd 0).1.le.trans ge) (add_le_add_right ab x)
    have L := mul_le_mul_of_nonneg_left t.1 hd.le
    have U := mul_le_mul_of_nonneg_left t.2 hd.le
    dsimp [lo,hi,k]
  · rw [add_div' _ _ x xp.ne', div_le_div_iff_of_pos_right xp]
    linarith only [h.1,L]
  · rw [add_div' _ _ x xp.ne', div_le_div_iff_of_pos_right xp]
    linarith only [h.2,U]
end ModularTwelve

