import WitnessAttainment
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ModularTwelve
open Real Set MeasureTheory Filter
open scoped Topology

/-- Edge x*₁ and the primitive N of half the positive-axis zero density. -/
noncomputable def spinEdge := criticalSlit/2
noncomputable def edgeInverse (x : ℝ) := arcosh (max 1 (sinh (π*x)))/π
noncomputable def spinCount (x : ℝ) := ∫ y in spinEdge..x,(2/3:ℝ)*edgeInverse y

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

/-- Global occupancy bounds for the positive sites. These also control the detuning widths. -/
theorem spin_count_increment {x y : ℝ} (hx : spinEdge≤x) (hy : x≤y) :
    (y-x)^2/3 ≤ spinCount y-spinCount x ∧ spinCount y-spinCount x≤(y^2-x^2)/3 := by
  have ii := count_integrand_cont.intervalIntegrable (μ:=volume)
  have add := intervalIntegral.integral_add_adjacent_intervals (ii spinEdge x) (ii x y)
  have eq : spinCount y-spinCount x=(∫ z in x..y,(2/3:ℝ)*edgeInverse z) := by
    unfold spinCount; linarith only [add]
  rw [eq]
  have ii1 := (show Continuous (fun z : ℝ => (2/3:ℝ)*(z-x)) by fun_prop).intervalIntegrable (μ:=volume) x y
  have ii2 := (show Continuous (fun z : ℝ => (2/3:ℝ)*z) by fun_prop).intervalIntegrable (μ:=volume) x y
  have L := intervalIntegral.integral_mono_on hy ii1 (ii x y) (fun z hz => by
    have B := (edge_inverse_bounds (hx.trans hz.1)).1
    linarith only [B,hx])
  have U := intervalIntegral.integral_mono_on hy (ii x y) ii2 (fun z hz =>
    mul_le_mul_of_nonneg_left (edge_inverse_bounds (hx.trans hz.1)).2 (by norm_num))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f:=fun t : ℝ => t) (continuous_id.intervalIntegrable x y)
    (intervalIntegrable_const (c:=x)),integral_id,intervalIntegral.integral_const,smul_eq_mul] at L
  rw [intervalIntegral.integral_const_mul (2/3:ℝ) (fun z : ℝ => z),integral_id] at U
  exact ⟨by linarith only [L],by linarith only [U]⟩

private theorem count_edge : spinCount spinEdge=0 := by simp [spinCount]

private theorem count_strict : StrictMonoOn spinCount (Ici spinEdge) := by
  intro x hx y _ hy
  have B := (spin_count_increment hx hy.le).1
  linarith only [B,sq_pos_of_pos (sub_pos.mpr hy)]

/-- Existence and uniqueness of each quantile, for every positive real charge level. -/
theorem spin_quantile_exists {s : ℝ} (hs : 0<s) : ∃! x : ℝ,spinEdge<x ∧ spinCount x=s := by
  let y := spinEdge+√(3*s)
  have ey : spinEdge≤y := le_add_of_nonneg_right (sqrt_nonneg _)
  have ub := (spin_count_increment (le_refl spinEdge) ey).1
  rw [count_edge,sub_zero] at ub
  have ys : s≤spinCount y := by
    dsimp only [y] at ub; rw [add_sub_cancel_left,Real.sq_sqrt (by positivity)] at ub; linarith only [ub]
  have cont : Continuous spinCount := intervalIntegral.continuous_primitive (μ:=volume) count_integrand_cont.intervalIntegrable spinEdge
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc ey cont.continuousOn (show s∈Icc (spinCount spinEdge) (spinCount y) by rw [count_edge]; exact ⟨hs.le,ys⟩)
  have H : spinEdge<x := lt_of_le_of_ne hx.1 (by intro e; subst x; rw [count_edge] at ex; linarith)
  refine ⟨x,⟨H,ex⟩,?_⟩
  rintro z ⟨hz,eq⟩
  exact count_strict.injOn hz.le H.le (eq.trans ex.symm)

/-- Zero-based index: index 0 is the paper's n=2, with charge 7/4. -/
noncomputable def spinSite (d : ℝ) (n : ℕ) : ℝ :=
  if hd : 0<d then Classical.choose (spin_quantile_exists (s:=((n:ℝ)+7/4)/d) (by positivity)).exists else spinEdge

theorem spin_site_spec {d : ℝ} (hd : 0<d) (n : ℕ) :
    spinEdge<spinSite d n ∧ spinCount (spinSite d n)=((n:ℝ)+7/4)/d := by
  simp only [spinSite,hd,dite_true]
  exact Classical.choose_spec (spin_quantile_exists (s:=((n:ℝ)+7/4)/d) (by positivity)).exists

theorem spin_site_spacing {d : ℝ} (hd : 0<d) (n : ℕ) :
    0<spinSite d (n+1)-spinSite d n ∧ spinSite d (n+1)-spinSite d n≤√(3/d) := by
  have lo := spin_site_spec hd n
  have hi := spin_site_spec hd (n+1)
  have diff : spinCount (spinSite d (n+1))-spinCount (spinSite d n)=1/d := by
    rw [hi.2,lo.2,Nat.cast_add,Nat.cast_one]; ring
  have ord : spinSite d n<spinSite d (n+1) := (count_strict.lt_iff_lt lo.1.le hi.1.le).1
    (by linarith only [diff,one_div_pos.mpr hd])
  have B := (spin_count_increment lo.1.le ord.le).1
  rw [diff] at B
  exact ⟨sub_pos.mpr ord,Real.le_sqrt_of_sq_le (by linarith only [B,show 3/d=3*(1/d) by ring])⟩

theorem spin_first_site_limit : Tendsto (fun d : ℝ => spinSite d 0) atTop (𝓝 spinEdge) := by
  have zero : Tendsto (fun d : ℝ => √((3*(7/4:ℝ))/d)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.const_mul (3*(7/4:ℝ))).sqrt)
  have upper : Tendsto (fun d : ℝ => spinEdge+√((3*(7/4:ℝ))/d)) atTop (𝓝 spinEdge) := by
    simpa only [add_zero] using zero.const_add spinEdge
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=spinEdge)) upper
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd using (spin_site_spec hd 0).1.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    have H := spin_site_spec hd 0
    have B := (spin_count_increment (le_refl spinEdge) H.1.le).1
    rw [count_edge,sub_zero,H.2,Nat.cast_zero,zero_add] at B
    have b := Real.le_sqrt_of_sq_le (show (spinSite d 0-spinEdge)^2≤3*(7/4)/d by
      linarith only [B,show 3*(7/4)/d=3*((7/4)/d) by ring])
    linarith only [b]

end ModularTwelve
