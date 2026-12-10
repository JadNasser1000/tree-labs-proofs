import RadialVacuum
import HankelStrip

namespace ModularTwelve
open Real MeasureTheory Set

private theorem circle_sector (u : ℝ) (hu : 0≤u) :
    radialI u≤4*(∫ θ in (0:ℝ)..1/4,exp (u*cos θ)) := by
  let G := fun θ : ℝ => exp (u*cos θ)
  let b : ℝ := 1/4
  have bc : b≤π := by dsimp [b]; linarith [Real.two_le_pi]
  have ct : Continuous G := by dsimp [G]; fun_prop
  have ii := ct.intervalIntegrable (μ:=volume)
  have m : AntitoneOn G (Icc 0 π) := by
    intro x hx y hy hxy
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy) hu)
  have low := intervalIntegral.integral_mono_on (μ:=volume) (show 0≤b by norm_num [b])
    (intervalIntegrable_const (c:=G b)) (ii 0 b) (fun θ hθ => m ⟨hθ.1,hθ.2.trans bc⟩ ⟨by norm_num [b],bc⟩ hθ.2)
  have up := intervalIntegral.integral_mono_on (μ:=volume) bc (ii b π) (intervalIntegrable_const (c:=G b))
    (fun θ hθ => m ⟨by norm_num [b],bc⟩ ⟨(show 0≤b by norm_num [b]).trans hθ.1,hθ.2⟩ hθ.1)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at low up
  have half := intervalIntegral.integral_add_adjacent_intervals (ii 0 b) (ii b π)
  have both := intervalIntegral.integral_add_adjacent_intervals (ii 0 π) (ii π (2*π))
  have symm (θ : ℝ) : G (2*π-θ)=G θ := by simp [G,cos_sub]
  have j := intervalIntegral.integral_comp_sub_left (a:=π) (b:=2*π) G (2*π)
  simp only [symm,sub_self,show 2*π-π=π by ring] at j
  change (∫ θ in (0:ℝ)..2*π,G θ)/(2*π)≤4*(∫ θ in (0:ℝ)..b,G θ)
  apply (div_le_iff₀ (by positivity)).2
  dsimp only [b] at *
  nlinarith only [low,up,half,both,j,mul_le_mul_of_nonneg_left low (sub_nonneg.mpr bc)]

theorem spin_vac_weight_nonneg {α t : ℝ} (ha : 2≤α) (ht : 0≤t) : 0≤radialVacuum α t := by
  let A := 4*π*α
  let k := A*(1-√(1-1/α))
  have nn (x : ℝ) : 0≤chiral A k x := physical_chiral_nonneg ha x
  rw [radial_vacuum_angular ha ht]
  exact div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun θ _ => mul_nonneg (nn _) (nn _))) (by positivity)

/-- On all radii above one inverse Fourier scale the full leading Bessel moment is
bounded by a polynomial times the physical double-difference vacuum. -/
theorem principal_bessel_comparison {α t : ℝ} (ha : 2≤α) (ht : 1/(4*π*α)≤t) :
    let A := 4*π*α
    radialI (2*A*t) ≤ (8192*π*A^4)*radialVacuum α t := by
  let A := 4*π*α
  let k := A*(1-√(1-1/α))
  have ap : 0<α := by linarith
  have Ap : 0<A := by dsimp [A]; positivity
  have A1 : 1≤A := by dsimp [A]; nlinarith only [ha,mul_le_mul_of_nonneg_right Real.two_le_pi (show 0≤α by linarith)]
  have ht' : 1/A≤t := ht
  have tp := (one_div_pos.mpr Ap).le.trans ht'
  let d := 1/(2*A)
  let B := (1/(4*A))^2/2
  have dp : 0<d := by dsimp [d]; positivity
  have d1 : d≤1 := (div_le_one (by positivity : 0<2*A)).2 (by linarith)
  have small : 1/(4*A)≤1-exp (-d) := by
    have ee := Real.add_one_le_exp d
    have low : d/2≤1-(exp d)⁻¹ := by
      rw [le_sub_iff_add_le,←mul_le_mul_iff_left₀ (exp_pos d),add_mul,inv_mul_cancel₀ (exp_pos d).ne',one_mul]
      have δ : 0≤1-d/2 := by linarith
      have r := mul_le_mul_of_nonneg_left ee δ
      nlinarith only [r,mul_nonneg dp.le (sub_nonneg.mpr d1)]
    rw [exp_neg]; convert low using 1; dsimp [d]; ring
  have step (x : ℝ) (ax : t/2≤x) : B*exp (A*x)≤chiral A k x := by
    have gates := cardy_gap_parameter ha
    have hk : 1≤k := gates.1
    have x0 : 0≤x := (div_nonneg tp (by norm_num : (0:ℝ)≤2)).trans ax
    have dk : d≤k*x := by
      have H := div_le_div_of_nonneg_right ht' (by norm_num : (0:ℝ)≤2)
      dsimp only [d]; nlinarith only [H,ax,mul_le_mul_of_nonneg_right hk x0,show 1/(2*A)=(1/A)/2 by ring]
    have lo := chiral_lower gates.2 x0 dp.le dk
    apply le_trans _ lo
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) small 2) (by norm_num)
  let G := fun θ : ℝ => exp ((2*A*t)*cos θ)
  have bound (θ : ℝ) (hθ : θ∈Icc (0:ℝ) (1/4)) : B^2*G θ≤angular A k t θ := by
    have non := hθ.1
    have as := abs_sin_le_abs (x:=θ)
    rw [abs_of_nonneg non] at as
    have hc := one_sub_sq_div_two_le_cos (x:=θ)
    have h2 := pow_le_pow_left₀ non hθ.2 2
    have one : 1/2≤cos θ-sin θ := by nlinarith only [hc,h2,(abs_le.mp as).2,hθ.2]
    have two : 1/2≤cos θ+sin θ := by nlinarith only [hc,h2,(abs_le.mp as).1,hθ.2]
    have L := step _ (by linarith only [mul_le_mul_of_nonneg_left one tp] : t/2≤t*(cos θ-sin θ))
    have R := step _ (by linarith only [mul_le_mul_of_nonneg_left two tp] : t/2≤t*(cos θ+sin θ))
    have b0 : 0≤B := by dsimp [B]; positivity
    have low := mul_le_mul L R (mul_nonneg b0 (exp_pos _).le) ((mul_nonneg b0 (exp_pos _).le).trans L)
    change _≤chiral _ _ _*chiral _ _ _
    apply le_trans (le_of_eq ?_) low
    rw [mul_mul_mul_comm B _ B _,←exp_add,←sq]; dsimp only [G]; ring_nf
  have cc : Continuous (angular A k t) := by unfold angular chiral; fun_prop
  have I := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1/4)
    ((show Continuous (fun θ : ℝ => B^2*G θ) by dsimp [G]; fun_prop).intervalIntegrable _ _)
    (cc.intervalIntegrable _ _) bound
  rw [intervalIntegral.integral_const_mul] at I
  have non (θ : ℝ) : 0≤angular A k t θ := mul_nonneg (physical_chiral_nonneg ha _) (physical_chiral_nonneg ha _)
  have rest := intervalIntegral.integral_nonneg (μ:=volume) (by linarith [Real.two_le_pi] : (1/4:ℝ)≤2*π) (f:=angular A k t) (fun θ _ => non θ)
  have split := intervalIntegral.integral_add_adjacent_intervals (cc.intervalIntegrable (μ:=volume) 0 (1/4)) (cc.intervalIntegrable (1/4) (2*π))
  have V := (div_eq_iff (by positivity : 2*π≠0)).1 (radial_vacuum_angular ha tp).symm
  change (∫ θ in (0:ℝ)..2*π,angular A k t θ)=radialVacuum α t*(2*π) at V
  have circ := circle_sector (2*A*t) (by positivity)
  change radialI (2*A*t)≤4*(∫ θ in (0:ℝ)..1/4,G θ) at circ
  have scaled := mul_le_mul_of_nonneg_left circ (sq_nonneg B)
  have final : B^2*radialI (2*A*t)≤8*π*radialVacuum α t := by linarith only [scaled,I,rest,split,V]
  have eq : B^2=1/(1024*A^4) := by dsimp [B]; ring
  rw [eq,one_div_mul_eq_div] at final
  have out := (div_le_iff₀ (by positivity : 0<1024*A^4)).mp final
  change radialI (2*A*t)≤_
  calc
    _≤_ := out
    _=_ := by ring
end ModularTwelve
