import MidpointMass
import SiteEnvelopeEstimates

namespace ModularTwelve
open Real Set

/-- Undetuned logarithmic mass at positive physical displacement. -/
noncomputable def bandProfile (u : ℝ) :=
  2*(log (exp (π*u)+1)-log (exp (π*u)-1))

theorem profile_log_pair {u : ℝ} (hu : 0<u) :
    bandProfile u = -log (limitingSitePair u) := by
  let Z := exp (π*u)
  have zp : 0<Z := exp_pos _
  have zo : 1<Z := one_lt_exp_iff.mpr (mul_pos pi_pos hu)
  unfold bandProfile limitingSitePair
  rw [abs_of_pos hu,neg_mul,exp_neg]
  change 2*(log (Z+1)-log (Z-1))= -log (((1-Z⁻¹)/(1+Z⁻¹))^2)
  rw [show (1-Z⁻¹)/(1+Z⁻¹)=(Z-1)/(Z+1) by field_simp,
      log_pow,log_div (sub_pos.mpr zo).ne' (by positivity)]
  ring

theorem translated_zero_profile {s : ℝ} (hs : s≠0) :
    -log (translatedFactor s 0)=bandProfile |s| := by
  let Z := exp (π*|s|)
  have zp : 0<Z := exp_pos _
  have zo : 1<Z := one_lt_exp_iff.mpr (mul_pos pi_pos (abs_pos.mpr hs))
  have c : cosh (π*s)=cosh (π*|s|) := by
    rw [←abs_of_pos pi_pos,←abs_mul,cosh_abs,abs_of_pos pi_pos]
  unfold translatedFactor bandProfile
  rw [mul_zero,cos_zero,c,cosh_eq,exp_neg]
  change -log (((Z+Z⁻¹)/2-1)/((Z+Z⁻¹)/2+1))=2*(log (Z+1)-log (Z-1))
  rw [show ((Z+Z⁻¹)/2-1)/((Z+Z⁻¹)/2+1)=((Z-1)/(Z+1))^2 by field_simp; ring,
      log_pow,log_div (sub_pos.mpr zo).ne' (by positivity)]
  ring

private theorem profile_deriv {u : ℝ} (hu : 0<u) :
    HasDerivAt bandProfile (-(2*π)/sinh (π*u)) u := by
  let Z := exp (π*u)
  have zp : 0<Z := exp_pos _
  have zo : 1<Z := one_lt_exp_iff.mpr (mul_pos pi_pos hu)
  have f : HasDerivAt (fun t : ℝ => exp (π*t)) (Z*π) u := by
    simpa [Z] using ((hasDerivAt_id u).const_mul π).exp
  have g := (((f.add_const 1).log (show Z+1≠0 by positivity)).sub
    ((f.sub_const 1).log (sub_pos.mpr zo).ne')).const_mul 2
  convert g using 1
  · rfl
  rw [sinh_eq,exp_neg]
  change -(2*π)/((Z-Z⁻¹)/2)=2*(Z*π/(Z+1)-Z*π/(Z-1))
  have Zsq : Z^2-1 ≠ 0 := by nlinarith only [mul_pos (sub_pos.mpr zo) (show 0<Z+1 by positivity)]
  field_simp [Zsq]
  ring

private theorem exp_cubic (v : ℝ) (hv : 0≤v) : (1+v)^3 ≤ 27*exp (π*v/2) := by
  have B : 1+v≤3*exp (v/3) := by linarith only [add_one_le_exp (v/3)]
  have H := pow_le_pow_left₀ (show 0≤1+v by linarith) B 3
  rw [mul_pow,←exp_nat_mul] at H
  norm_num at H
  rw [show 3*(v/3)=v by ring] at H
  have P : v≤π*v/2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr Real.two_le_pi) hv]
  have W := exp_le_exp.mpr P
  linarith only [H,W]

private theorem derivative_majorant {v : ℝ} (hv : 0<v) :
    2*π/sinh (π*v) ≤ 108/(v*(1+v)^3) := by
  let t := π*v/2
  have tp : 0<t := by dsimp [t]; positivity
  have T : sinh (π*v)=2*sinh t*cosh t := by rw [←sinh_two_mul]; congr 1; dsimp [t]; ring
  have A := self_le_sinh_iff.mpr tp.le
  have B : exp t ≤ 2*cosh t := by rw [cosh_eq]; linarith only [exp_pos (-t)]
  have C := mul_le_mul A B (exp_pos t).le (sinh_nonneg_iff.mpr tp.le)
  have K := mul_le_mul_of_nonneg_left (exp_cubic v hv.le) tp.le
  change t*(1+v)^3≤t*(27*exp t) at K
  rw [div_le_div_iff₀ (sinh_pos_iff.mpr (mul_pos pi_pos hv)) (by positivity),T]
  dsimp only [t] at *
  nlinarith only [K,C]

/-- A rational integrable bound on the far tail of the limiting profile. -/
theorem profile_tail {v : ℝ} (hv : 0<v) : bandProfile v ≤ 108/(v*(1+v)^2) := by
  let t := π*v/2
  let Z := exp (π*v)
  have tp : 0<t := by dsimp [t]; positivity
  have zp : 0<Z := exp_pos _
  have zo : 1<Z := one_lt_exp_iff.mpr (mul_pos pi_pos hv)
  have A : π*v*exp t ≤ Z-1 := by
    have p := mul_le_mul_of_nonneg_right (self_le_sinh_iff.mpr tp.le) (exp_pos t).le
    have w : 2*(sinh t*exp t)=Z-1 := by
      unfold Z; rw [sinh_eq,exp_neg,show π*v=t+t by dsimp [t]; ring,exp_add]; field_simp

    change π*v*exp t≤_ ; dsimp only [t] at p w ⊢; linarith only [p,w]
  have K := exp_cubic v hv.le
  have P : (1+v)^2≤27*exp t := by
    apply le_trans _ K
    simp only [pow_succ (1+v) 2]
    nlinarith only [mul_nonneg (sq_nonneg (1+v)) hv.le]
  have W := Real.log_le_sub_one_of_pos (div_pos (show 0<Z+1 by positivity) (sub_pos.mpr zo))
  rw [Real.log_div (by positivity) (sub_pos.mpr zo).ne'] at W
  have R : (Z+1)/(Z-1)-1=2/(Z-1) := by field_simp; ring
  rw [R] at W
  change 2*(log (Z+1)-log (Z-1))≤_
  apply (mul_le_mul_of_nonneg_left W (by norm_num : (0:ℝ)≤2)).trans
  rw [mul_div_assoc',div_le_div_iff₀ (sub_pos.mpr zo) (by positivity)]
  have U := mul_le_mul_of_nonneg_left P hv.le
  have V : v*exp t≤π*v*exp t := by
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num : (1:ℝ)≤2) two_le_pi)) hv.le]
  linarith only [U,V,A]

/-- Translating the physical position away from the count coordinate costs the
quadratic position error times a summable rational derivative majorant. -/
theorem profile_displacement {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    bandProfile v - bandProfile u ≤ 108/(v*(1+v)^3)*|u-v| := by
  let D := 108/(v*(1+v)^3)
  have D0 : 0≤D := by unfold D; positivity
  by_cases H : v≤u
  · let f := fun t => bandProfile t + D*t
    have deriv {t : ℝ} (ht : v≤t) : HasDerivAt f (-(2*π)/sinh (π*t)+D) t := by
      simpa [f,Pi.add_def] using (profile_deriv (hv.trans_le ht)).add ((hasDerivAt_id t).const_mul D)
    have mono : MonotoneOn f (Ici v) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun t ht => (deriv ht).continuousAt.continuousWithinAt)
        (fun t ht => (deriv (interior_subset ht)).hasDerivWithinAt)
      intro t ht
      have vt : v≤t := interior_subset ht
      have d := div_le_div_of_nonneg_left (show 0≤2*π by positivity) (sinh_pos_iff.mpr (mul_pos pi_pos hv))
        (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left vt pi_pos.le))
      have K := d.trans (derivative_majorant hv)
      dsimp only [D]; rw [neg_div]; linarith only [K]
    have M := mono (show v∈Ici v by simp) H H
    rw [abs_of_nonneg (sub_nonneg.mpr H)]
    dsimp only [f,D] at M; linarith only [M]
  · have uv := le_of_not_ge H
    have mono : AntitoneOn bandProfile (Ici u) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
        (fun t ht => (profile_deriv (hu.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => (profile_deriv (hu.trans_le (interior_subset ht))).hasDerivWithinAt)
      intro t ht
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [pi_pos]) (sinh_pos_iff.mpr (mul_pos pi_pos (hu.trans_le (interior_subset ht)))).le
    have M := mono (show u∈Ici u by simp) uv uv
    exact (sub_nonpos.mpr M).trans (mul_nonneg D0 (abs_nonneg _))

theorem profile_midpoint {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    2*bandProfile ((u+v)/2) ≤ bandProfile u+bandProfile v := by
  have convex : ConvexOn ℝ (Ioi 0) bandProfile := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ioi _)
      (fun t ht => (profile_deriv ht).continuousAt.continuousWithinAt)
      (fun t ht => (profile_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro a ha b hb ab
    have ap : 0<a := interior_subset ha
    have bp : 0<b := interior_subset hb
    rw [(profile_deriv ap).deriv,(profile_deriv bp).deriv,neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (sinh_pos_iff.mpr (mul_pos pi_pos ap))
      (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left ab pi_pos.le))
  have J := convex.2 hu hv (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simp only [smul_eq_mul] at J
  rw [show (1/2:ℝ)*u+1/2*v=(u+v)/2 by ring] at J
  linarith only [J]

end ModularTwelve
