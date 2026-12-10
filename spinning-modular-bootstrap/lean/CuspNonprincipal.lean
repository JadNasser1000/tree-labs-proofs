import CuspPrincipal
import CuspVacuum

namespace ModularTwelve
open MeasureTheory Real Set Filter
open scoped Topology

/-- The complete analytic alternative for a nonconstant eigencomponent whose vacuum
contribution exceeds half the constant character's exterior mass. -/
theorem nonprincipal_character_barrier {α q r v : ℝ} (ha : 2≤α) (hq : 2≤q)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit)
    (small : (4*π*α)*exp (-((4*π*α)*criticalSlit/4))≤radialConstant/128)
    {g h f : ℝ → ℝ} (gc : Continuous g) (hc : Continuous h)
    (hi : IntegrableOn (besselMass ((4*π*α)/q) h) (Ioi 0))
    (order : (∫ t in Ioi (0:ℝ),besselMass ((4*π*α)/q) h t)≤∫ t in Ioi (0:ℝ),besselMass ((4*π*α)/q) g t)
    (mi : IntegrableOn (principalMass α f) (Ioi r)) (fp : ∀ t∈Ioi r,0≤f t)
    (dom : ∀ t∈Ioi r,|g t|≤2*f t)
    (eig : ∀ t : ℝ,0≤t → ‖radialHankel ((4*π*α)/q) h (t:ℂ)‖=|g t|)
    (vp : 0<v) (pick : (∫ t in Ioi r,principalMass α f t)≤2*v)
    (vac : ∀ _ : IntegrableOn (besselMass ((4*π*α)/q) g) (Ioi 0),
      v≤16*((4*π*α)/q)*(∫ t in Ioi (0:ℝ),besselMass ((4*π*α)/q) g t)) :
    let A := 4*π*α
    let l := (criticalSlit-r)/4
    (A/q)*r≤log (8*A)+log (1+128*tailCoefficient*A^2/l)+1 := by
  let A := 4*π*α
  let a := A/q
  let M := ∫ t in Ioi (0:ℝ),besselMass a g t
  let J := ∫ t in (0:ℝ)..r,besselMass a g t
  let E := ∫ t in Ioi r,principalMass α f t
  let k := 2*exp (-(A*criticalSlit/4))/radialConstant
  have cp : 0<α := by linarith
  have Ap : 0<A := by dsimp [A]; positivity
  have A1 : 1≤A := by dsimp [A]; nlinarith only [ha,mul_le_mul_of_nonneg_right Real.two_le_pi cp.le]
  have ac : 0<a := div_pos Ap (by linarith)
  have aA : a≤A := div_le_self Ap.le (by linarith)
  have rp : 0≤r := (half_pos critical_slit_value.1).le.trans hr
  have rc := radial_constant_pos
  have kp : 0≤k := by dsimp [k]; positivity
  have eq (t : ℝ) (ht : t∈Ioi r) : principalMass α f t=f t*radialVacuum α t*t := by
    rw [principalMass,abs_of_nonneg (fp t ht)]
  have meas := measurableSet_Ioi (a:=r)
  have fi := mi.congr_fun eq meas
  obtain ⟨extI,extB⟩ := cusp_exterior_mass ha hq hr gc.measurable dom fi
  rw [←setIntegral_congr_fun meas eq] at extB
  change (∫ t in Ioi r,besselMass a g t)≤k*E at extB
  have cont : Continuous (besselMass a g) := (gc.abs.mul (continuous_radial_i.comp (by fun_prop))).mul continuous_id
  have inside := cont.intervalIntegrable (μ:=volume) 0 r
  have bi : IntegrableOn (besselMass a g) (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi rp,integrableOn_union]
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le rp).mp inside,extI⟩
  have split := intervalIntegral.integral_interval_add_Ioi bi extI
  change J+_=M at split
  have bound : v≤16*a*M := vac bi
  have mp : 0<M := by by_contra! h; nlinarith only [vp,bound,mul_nonpos_of_nonneg_of_nonpos ac.le h]
  have Ebound : E≤32*a*M := by change E≤2*v at pick; linarith only [pick,bound]
  have scale : k*(32*a)≤1/2 := by
    have sm := mul_le_mul_of_nonneg_right aA (exp_pos (-(A*criticalSlit/4))).le
    dsimp only [k]
    rw [div_mul_eq_mul_div,div_le_iff₀ rc]
    change A*exp (-(A*criticalSlit/4))≤radialConstant/128 at small
    linarith only [sm,small]
  have half : (∫ t in Ioi r,besselMass a g t)≤M/2 := by
    calc
      _≤k*(32*a*M) := extB.trans (mul_le_mul_of_nonneg_left Ebound kp)
      _=(k*(32*a))*M := by ring
      _≤M/2 := by linarith only [mul_le_mul_of_nonneg_right scale mp.le]
  have MJ : M≤2*J := by linarith only [split,half]
  have jp : 0<J := by linarith only [mp,MJ]
  have supb : 2*a*M≤4*A*J := by
    nlinarith only [mul_le_mul_of_nonneg_left MJ ac.le,mul_le_mul_of_nonneg_right aA jp.le]
  have em : E≤64*A*J := by
    nlinarith only [Ebound,mul_le_mul_of_nonneg_left MJ ac.le,mul_le_mul_of_nonneg_right aA jp.le]
  have U := tail_coefficient_pos
  have dabs (t : ℝ) (ht : t∈Ioi r) : |g t|≤2*|f t| := by rw [abs_of_nonneg (fp t ht)]; exact dom t ht
  obtain ⟨ti,tm⟩ := integrated_cusp_tail ha hr (by norm_num : (0:ℝ)≤2) gc mi dabs
  have sA : √A≤A := Real.sqrt_le_iff.mpr ⟨Ap.le,by nlinarith only [mul_nonneg Ap.le (sub_nonneg.mpr A1)]⟩
  have tail : (∫ t in Ioi r,|g t| *exp (2*A*t))≤128*tailCoefficient*A^2*J := by
    apply tm.trans
    calc
      _ ≤ (2*tailCoefficient*√A)*(64*A*J) := mul_le_mul_of_nonneg_left em (by positivity)
      _ ≤ (2*tailCoefficient*A)*(64*A*J) := by gcongr
      _ = _ := by ring
  have wc : Continuous (fun t : ℝ => radialI (2*a*t)) := continuous_radial_i.comp (by fun_prop)
  obtain ⟨m,hm,peak⟩ := radial_interior_peak rp hr1.le gc wc (a:=a) (fun t ht =>
    (radial_i_bounds (show 0≤2*a*t by have := ht.1; positivity)).2.trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ)≤2)))
  have res := (radial_mass_barrier ac Ap.le hr hr1 hm jp (show 1≤4*A by linarith)
    (show 0≤128*tailCoefficient*A^2 by positivity) hc.measurable hi eig peak ((mul_le_mul_of_nonneg_left order (by positivity : 0≤2*a)).trans supb) ti tail).2 q hq rfl
  simpa only [show 2*(4*A)=8*A by ring] using res
end ModularTwelve
