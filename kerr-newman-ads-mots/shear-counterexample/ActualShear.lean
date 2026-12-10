import CornerRecovery

noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Cauchy Treelabs.CollarProgram Treelabs.Nagumo
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

def equator : Point := Pi.single 0 1

theorem equatorial_latitude_differential :
    D 0 (latitude true) equator = -1 ∧ D 1 (latitude true) equator = 0 := by
  let c (a : ℂ) := hasDerivAt_const (0:ℂ) a
  have ax (i : I) := (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt equator
  have ht : AnalyticAt ℂ t equator := ((ax 0).pow 2).add ((ax 1).pow 2)
  have hb : b equator ≠ 0 := by norm_num [b,t,equator,Pi.single_apply]
  have ha : AnalyticAt ℂ (latitude true) equator := by
    unfold latitude b
    fun_prop (disch := exact hb)
  have calcD (a : I) : D a (latitude true) equator =
      deriv (fun s : ℂ => latitude true (equator+s • axis a)) 0 := by
    have lin : HasDerivAt (fun s : ℂ => equator+s • axis a) (axis a) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const (axis a)).const_add equator
    have hc : HasFDerivAt (latitude true) (fderiv ℂ (latitude true) equator) (equator + (0:ℂ) • axis a) := by simpa using ha.differentiableAt.hasFDerivAt
    have h := (hc.comp_hasDerivAt 0 (show
      HasDerivAt (fun s : ℂ => equator+s • axis a) (axis a) 0 from lin))
    exact h.deriv.symm
  have one (s : ℂ) : latitude true (equator+s • axis 0) =
      (1-(1+s)^2)/(1+(1+s)^2) := by simp [latitude,b,t,equator,axis,Pi.single_apply]
  have two (s : ℂ) : latitude true (equator+s • axis 1) =
      (1-(1+s^2))/(1+(1+s^2)) := by simp [latitude,b,t,equator,axis,Pi.single_apply]
  rw [calcD,calcD]
  simp_rw [one,two]
  have p := (((hasDerivAt_id (0:ℂ)).const_add 1).pow 2)
  have q := (c 1).add ((hasDerivAt_id (0:ℂ)).pow 2)
  constructor
  · convert ((c 1).sub p |>.div ((c 1).add p) (by norm_num)).deriv using 1 <;> norm_num; rfl
  · convert ((c 1).sub q |>.div ((c 1).add q) (by norm_num)).deriv using 1 <;> norm_num

theorem actual_equatorial_shear :
    h equator 0 0 = 1 ∧ h equator 1 1 = 1 ∧ h equator 0 1 = 0 ∧
    shear true equator 0 0 = 1/2 ∧ shear true equator 1 1 = -(1/2) ∧
    trace (prod2 (inverse (h equator)) (shear true equator)) = 0 := by
  obtain ⟨h0,h1⟩ := equatorial_latitude_differential
  have hm (i j : I) : h equator i j = (if i=j then 1 else 0) := by
    fin_cases i <;> fin_cases j <;>
      norm_num [h,metric,t,b,ident,equator,Pi.single_apply]
  dsimp only [trace,prod2,tr2,shear,inverse,det]
  norm_num [hm,h0,h1]

/-- In the same chart that supplies the real collar solution, the recovered
outgoing second form has a nonzero component at the equator. -/
theorem recovered_nonzero_shear :
    (extrinsic true equator 0 0 + areaSecond true equator 0 0)/(Real.sqrt 2:ℂ) ≠ 0 := by
  rw [(prescribed_null_forms true equator 0 0).1,actual_equatorial_shear.2.2.2.1]
  norm_num
end Treelabs.SeedCharts
