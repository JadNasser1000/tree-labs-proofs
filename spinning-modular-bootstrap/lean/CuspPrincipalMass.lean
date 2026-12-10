import CuspPrincipalWeight

namespace ModularTwelve
open Real MeasureTheory Set

noncomputable def principalMass (α : ℝ) (g : ℝ → ℝ) (t : ℝ) := |g t| *radialVacuum α t*t

theorem continuous_radial_i : Continuous radialI := by
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun u θ : ℝ => exp (u*cos θ)) (by change Continuous (fun p : ℝ × ℝ => exp (p.1*cos p.2)); fun_prop) 0 (2*π)).div_const _

private theorem bm_nonneg (a : ℝ) (ha : 0≤a) (g : ℝ → ℝ) {t : ℝ} (ht : 0≤t) : 0≤besselMass a g t :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (radial_i_bounds (by positivity : 0≤2*a*t)).1.le) ht

/-- For a genuine modulus-one Hankel eigenfunction, the missing small-radius
Bessel mass is absorbed in the full integral, uniformly at large Fourier scale. -/
theorem principal_total_bessel_mass {α : ℝ} (ha : 2≤α) (large : 4*exp 2≤4*π*α)
    {g : ℝ → ℝ} (gc : Continuous g) (mass : IntegrableOn (principalMass α g) (Ioi 0))
    (eig : ∀ t : ℝ,0≤t → ‖radialHankel (4*π*α) g (t:ℂ)‖=|g t|) :
    let A := 4*π*α
    IntegrableOn (besselMass A g) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ),besselMass A g t)≤(16384*π*A^4)*(∫ t in Ioi (0:ℝ),principalMass α g t) := by
  let A := 4*π*α
  let B := 8192*π*A^4
  let s := 1/A
  have ap : 0<α := by linarith
  have Ap : 0<A := by dsimp [A]; positivity
  have bp : 0≤B := by dsimp [B]; positivity
  have sp : 0<s := one_div_pos.mpr Ap
  have cc : Continuous (besselMass A g) := by
    unfold besselMass
    exact (gc.abs.mul (continuous_radial_i.comp (by fun_prop))).mul continuous_id
  have ip := (mass.mono_set (Ioi_subset_Ioi sp.le)).const_mul B
  have cmp (t : ℝ) (ht : s<t) : besselMass A g t≤B*principalMass α g t := by
    have H := principal_bessel_comparison ha ht.le
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (abs_nonneg (g t))) (sp.trans ht).le
    dsimp only [besselMass,principalMass,B,A]; convert h using 1; ring
  have hi : IntegrableOn (besselMass A g) (Ioi s) := ip.mono' cc.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => by
      rw [Real.norm_of_nonneg (bm_nonneg A Ap.le g (sp.le.trans ht.le))]; exact cmp t ht))
  have int : IntegrableOn (besselMass A g) (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi sp.le,integrableOn_union]
    exact ⟨(cc.integrableOn_Icc).mono_set Ioc_subset_Icc_self,hi⟩
  refine ⟨int,?_⟩
  let M := ∫ t in Ioi (0:ℝ),besselMass A g t
  have mp : 0≤M := integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun t ht => bm_nonneg A Ap.le g ht.le))
  have hstrip := (radial_hankel_strip Ap.le gc.measurable int).2.2
  have core (t : ℝ) (ht : t∈Icc 0 s) : besselMass A g t≤2*A*M*exp 2*s := by
    have val : |g t|≤2*A*M := (eig t ht.1).symm ▸ hstrip (t:ℂ) (by simp)
    have at2 : 2*A*t≤2 := by
      have o := (le_div_iff₀ Ap).1 (show t≤1/A from ht.2)
      linarith only [o,mul_comm t A]
    have i := (radial_i_bounds (show 0≤2*A*t by have := ht.1; positivity)).2.trans (exp_le_exp.mpr at2)
    exact mul_le_mul (mul_le_mul val i (radial_i_bounds (by have := ht.1; positivity)).1.le (by positivity))
      ht.2 ht.1 (by positivity)
  have coreI := intervalIntegral.integral_mono_on (μ:=volume) sp.le (cc.intervalIntegrable 0 s)
    (intervalIntegrable_const (c:=2*A*M*exp 2*s)) core
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at coreI
  have split := intervalIntegral.integral_interval_add_Ioi int hi
  have extI := integral_mono_ae hi ip (ae_restrict_of_forall_mem measurableSet_Ioi cmp)
  rw [integral_const_mul] at extI
  have VP : (∫ t in Ioi s,principalMass α g t)≤∫ t in Ioi (0:ℝ),principalMass α g t :=
    setIntegral_mono_set mass (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (spin_vac_weight_nonneg ha ht.le)) ht.le))
      (Filter.Eventually.of_forall (Ioi_subset_Ioi sp.le))
  have half : s*(2*A*M*exp 2*s)≤M/2 := by
    change (1/A)*(2*A*M*exp 2*(1/A))≤_
    rw [show (1/A)*(2*A*M*exp 2*(1/A))=(2*exp 2/A)*M by field_simp]
    have c : 2*exp 2/A≤1/2 := (div_le_iff₀ Ap).2 (by change 4*exp 2≤A at large; linarith)
    linarith only [mul_le_mul_of_nonneg_right c mp]
  change _+_=M at split
  change M≤_
  have ext := extI.trans (mul_le_mul_of_nonneg_left VP bp)
  dsimp only [B] at ext
  linarith only [split,coreI,half,ext]
end ModularTwelve
