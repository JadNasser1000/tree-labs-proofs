import Tangent
import LogBalance

namespace ModularTwelve
open Real Set MeasureTheory

private theorem atan_small {b : ℝ} (hb : 0<b) : arctan b ≤ b := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=b) (fun x _ => Real.hasDerivAt_arctan x)
    ((show Continuous (fun x : ℝ => 1/(1+x^2)) by
      fun_prop (disch := first | positivity | intro y; positivity)).intervalIntegrable 0 b)
  have K := intervalIntegral.integral_mono_on (μ:=volume) hb.le
    ((show Continuous (fun x : ℝ => 1/(1+x^2)) by
      fun_prop (disch := first | positivity | intro y; positivity)).intervalIntegrable 0 b)
    (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg x]))
  simpa [H] using K

/-- Sharp, compact-coordinate potential estimate for the subcritical slit. -/
theorem compact_subcritical_potential {a q b : ℝ} (ha : 0<a) (hq : 0<q)
    (hsq : q^2=1+a^2) (hb : 0<b) (hba : b≤a) (hb1 : b≤1) :
    log (q+√(a^2-b^2))-log (1+b^2)/2 -
      (2*b/π)*(∫ y in (0:ℝ)..1, Utip a q y/(b^2+y^2)) ≤ (2*b/π)*log a := by
  let C := log (q+a)
  let F := fun y : ℝ => smoothPart a q (y^2)
  let D := fun y : ℝ => b^2+y^2
  have hq1 : 1 ≤ q := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0<1+q by linarith),sq_nonneg a]
  have C0 : 0≤C := Real.log_nonneg (by linarith)
  have cd : Continuous (fun y : ℝ => 1/D y) := by
    dsimp [D]; fun_prop (disch := first | positivity | intro y; positivity)
  have wi : IntervalIntegrable (fun y => wallLog y/D y) volume 0 1 := by
    simpa only [div_eq_mul_inv,one_mul] using (wallLog_int 0 1).mul_continuousOn cd.continuousOn
  have fi : IntervalIntegrable (fun y => F y/D y) volume 0 1 := smooth_weight_int hq hb
  have ci : IntervalIntegrable (fun y => C*(1/D y)) volume 0 1 := (cd.intervalIntegrable 0 1).const_mul C
  have split : (∫ y in (0:ℝ)..1,Utip a q y/D y) =
      C*(arctan (1/b)/b) + (∫ y in (0:ℝ)..1,F y/D y) -
      (1/2:ℝ)*(∫ y in (0:ℝ)..1,wallLog y/D y) := by
    rw [← cauchy_weight_mass hb]
    change _ = C*(∫ y in (0:ℝ)..1,1/D y) + _ - _
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ci fi,← intervalIntegral.integral_sub (ci.add fi) (wi.const_mul _)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [Utip,F,smoothPart,C,wallLog]
    ring
  have tip := tip_integral ha hq hsq
  have tipSplit : (∫ y in (0:ℝ)..1,(Utip a q y-C)/y^2) =
      (∫ y in (0:ℝ)..1,F y/y^2)-(1/2:ℝ)*(∫ y in (0:ℝ)..1,wallLog y/y^2) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (smooth_tip_int ha hq) (wallLog_tip_int.const_mul _)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [Utip,F,smoothPart,C,wallLog]
    ring
  change (∫ y in (0:ℝ)..1,(Utip a q y-C)/y^2)=C-log a at tip
  rw [tipSplit] at tip
  have atan := Real.arctan_inv_of_pos hb
  have constBound : π/(2*b)*C-C*(arctan (1/b)/b) ≤ C := by
    rw [one_div b,atan]
    have e : π/(2*b)*C-C*((π/2-arctan b)/b) = C*(arctan b/b) := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hb).2 (atan_small hb)) C0).trans_eq (mul_one C)
  have smooth := smooth_comparison ha hq hb hba
  change π/(2*b)*smoothPart a q (-(b^2))+(∫ y in (0:ℝ)..1,F y/y^2)-
      (∫ y in (0:ℝ)..1,F y/D y) ≤ 0 at smooth
  have logarithm := logarithmic_comparison hb hb1
  change (∫ y in (0:ℝ)..1,wallLog y/D y)-(∫ y in (0:ℝ)..1,wallLog y/y^2) ≤ _ at logarithm
  have eq : log (q+√(a^2-b^2)) = C+smoothPart a q (-(b^2)) := by
    simp [C,smoothPart,sub_eq_add_neg]
  have fac : 0<π/(2*b) := by positivity
  apply (mul_le_mul_iff_right₀ fac).1
  rw [mul_sub,←mul_assoc,←mul_assoc,show π/(2*b)*(2*b/π) = 1 by field_simp,one_mul,one_mul,eq]
  change π/(2*b)*(C+smoothPart a q (-(b^2))-log (1+b^2)/2) -
    (∫ y in (0:ℝ)..1,Utip a q y/D y) ≤ log a
  rw [split]
  linarith only [constBound,smooth,logarithm,tip]

end ModularTwelve
