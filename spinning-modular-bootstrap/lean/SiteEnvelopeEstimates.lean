import EnvelopeKernel
import LogMass

namespace ModularTwelve
open Real Set

theorem one_sub_cos_quad (z : ℝ) : 1-cos z ≤ z^2/2 := by
  have h := abs_sin_le_abs (x:=z/2)
  have p := sq_le_sq.mpr h
  have c := cos_two_mul (z/2)
  rw [show 2*(z/2)=z by ring] at c
  nlinarith only [p,c,sin_sq_add_cos_sq (z/2)]

private theorem cosh_sub_one_quad (z : ℝ) : z^2/2 ≤ cosh z-1 := by
  have H := self_le_sinh_iff.mpr (abs_nonneg (z/2))
  rw [←abs_sinh] at H
  have p := sq_le_sq.mpr H
  have c := cosh_two_mul (z/2)
  rw [show 2*(z/2)=z by ring] at c
  nlinarith only [p,c,cosh_sq_sub_sinh_sq (z/2)]

/-- Detuning one site's imaginary part costs at most a square-summable inverse
square in the logarithm, even as the observation point follows a quantile. -/
theorem detuning_log_cost {s δ : ℝ} (hs : s≠0) (hc : 0≤cos (π*δ)) :
    log (translatedFactor s δ)-log (translatedFactor s 0) ≤ 2*(δ/s)^2 := by
  let A := cosh (π*s)
  let C := cos (π*δ)
  have K := cosh_sub_one_quad (π*s)
  have L := one_sub_cos_quad (π*δ)
  change (π*s)^2/2 ≤ A-1 at K
  change 1-C ≤ (π*δ)^2/2 at L
  have A1 : 1<A := by linarith only [K,sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero hs)]
  have C1 : C≤1 := cos_le_one _
  have Ap : 0<A-1 := sub_pos.mpr A1
  have Am : 0<A-C := by linarith
  have Ac : 0<A+C := by linarith only [A1,hc]
  have Ao : 0<A+1 := by linarith
  have u := Real.log_le_sub_one_of_pos (div_pos Am Ap)
  have v := Real.log_le_sub_one_of_pos (div_pos Ao Ac)
  rw [Real.log_div Am.ne' Ap.ne'] at u
  rw [Real.log_div Ao.ne' Ac.ne'] at v
  have q : (1-C)/(A-1)≤(δ/s)^2 := by
    rw [div_pow,div_le_div_iff₀ Ap (sq_pos_of_ne_zero hs)]
    have p := mul_le_mul_of_nonneg_right L (sq_nonneg s)
    have t := mul_le_mul_of_nonneg_right K (sq_nonneg δ)
    nlinarith only [p,t]
  have p : (1-C)/(A+C)≤(1-C)/(A-1) := by
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr C1) Ap (by linarith only [hc])
  rw [show (A-C)/(A-1)-1=(1-C)/(A-1) by field_simp; ring] at u
  rw [show (A+1)/(A+C)-1=(1-C)/(A+C) by field_simp; ring] at v
  unfold translatedFactor
  rw [mul_zero,cos_zero]
  change log ((A-C)/(A+C))-log ((A-1)/(A+1))≤_
  rw [Real.log_div Am.ne' Ac.ne',Real.log_div Ap.ne' Ao.ne']
  linarith only [u,v,p,q]

/-- The quantile coordinate measured in local physical length. -/
noncomputable def countOffset (x y : ℝ) : ℝ := ((3/2)*(spinCount y-spinCount x))/x

theorem local_count_comparison {x y : ℝ} (xp : 0<x) (xe : 8*spinEdge≤x)
    (yl : x/2≤y) (yu : y≤3*x/2) :
    |y-x|/4 ≤ |countOffset x y| ∧ |countOffset x y| ≤ 2*|y-x| ∧
    |countOffset x y-(y-x)| ≤ (spinEdge+|y-x|)*|y-x|/x := by
  have X : spinEdge≤x := by linarith
  have Y : spinEdge≤y := by linarith
  have er := count_coordinate_error X Y
  have E : |countOffset x y-(y-x)|≤(spinEdge+|y-x|)*|y-x|/x := by
    unfold countOffset; rw [div_sub' xp.ne',abs_div,abs_of_pos xp]
    apply (div_le_div_iff_of_pos_right xp).2
    exact er
  refine ⟨?_,?_,E⟩
  all_goals
    have B : |y-x|≤x/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have R := mul_le_mul_of_nonneg_right (show spinEdge+|y-x|≤3*x/4 by linarith only [B,xe,xp]) (abs_nonneg (y-x))
    have U := (le_div_iff₀ xp).mp E
    have V : |countOffset x y-(y-x)|≤3*|y-x|/4 := by
      apply (mul_le_mul_iff_of_pos_right xp).mp; linarith only [R,U]
  · have I := abs_sub_abs_le_abs_sub (y-x) (countOffset x y)
    rw [abs_sub_comm (y-x)] at I; linarith only [I,V]
  · have I := abs_sub_abs_le_abs_sub (countOffset x y) (y-x)
    linarith only [I,V,abs_nonneg (y-x)]

theorem local_site_detuning {d x : ℝ} (dp : 0<d) (xp : 0<x) (xe : 4*spinEdge≤x)
    (n : ℕ) (hy : x/2≤spinSite d n) :
    (spinSite d (n+1)-spinSite d n)/4 ≤ 1/((2*d/3)*x) := by
  have L := local_site_spacing dp n
  have G := (spin_site_spacing dp n).1
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show x/4≤spinSite d n-spinEdge by linarith only [xe,hy]) dp.le) G.le
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [L,H]

end ModularTwelve
