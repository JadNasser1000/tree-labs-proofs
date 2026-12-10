import ShiftWeights

namespace ModularTwelve
open Real Set MeasureTheory
open scoped ENNReal

private theorem chiral_sinh_integral (α : ℝ) {t : ℝ} (ht : 0<t) :
    let A := 4*π*α
    (∫ v in A*√(1-1/α)..A,sinh (v*t)) = vacuumChiral α t/t := by
  let A := 4*π*α
  let r := √(1-1/α)
  have der (v : ℝ) : HasDerivAt (fun z : ℝ => cosh (z*t)/t) (sinh (v*t)) v := by
    apply ((((hasDerivAt_id v).mul_const t).cosh).div_const t).congr_deriv
    simp [ht.ne']
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=A*r) (b:=A) (fun v _ => der v)
    ((show Continuous (fun v : ℝ => sinh (v*t)) by fun_prop).intervalIntegrable _ _)
  change _ = (cosh (A*t)-cosh ((A-A*(1-r))*t))/t
  rw [show A-A*(1-r)=A*r by ring,sub_div]
  exact H

private theorem chiral_strict {α t : ℝ} (hα : 2≤α) (ht : 0<t) : 0<vacuumChiral α t := by
  let A := 4*π*α
  let k := A*(1-√(1-1/α))
  obtain ⟨hk,hkA⟩ := cardy_gap_parameter hα
  have hkpos : 0<k := zero_lt_one.trans_le hk
  have hApos := hkpos.trans_le hkA
  change 0<cosh (A*t)-cosh ((A-k)*t)
  apply sub_pos.mpr
  exact cosh_strictMonoOn (mul_nonneg (sub_nonneg.mpr hkA) ht.le) (mul_pos hApos ht).le
    (mul_lt_mul_of_pos_right (sub_lt_self A hkpos) ht)

/-- Global contraction of the vacuum-weighted shift Jacobian, including shifts of size zero. -/
theorem shift_jacobian_le_one {α n t : ℝ} (hα : 2≤α) (hn : 0≤n) (ht : 0<t) :
    shiftJacobian α n t≤1 := by
  let A := 4*π*α
  let r := √(1-1/α)
  let u := shiftedRadius α n t
  have ha : 0<α := by linarith
  have hA : 0<A := by dsimp [A]; positivity
  have htu : t≤u := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (div_nonneg hn ha.le))
  have hu := ht.trans_le htu
  have hr : r≤1 := Real.sqrt_le_one.2 (by linarith [one_div_pos.mpr ha])
  have ar := mul_le_of_le_one_right hA.le hr
  have H := intervalIntegral.integral_mono_on (μ:=volume) ar
    ((show Continuous (fun v : ℝ => sinh (v*t)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun v : ℝ => sinh (v*u)) by fun_prop).intervalIntegrable _ _)
    (fun v hv => sinh_le_sinh.2 (mul_le_mul_of_nonneg_left htu
      ((mul_nonneg hA.le (Real.sqrt_nonneg _)).trans hv.1)))
  change (∫ v in A*r..A,sinh (v*t)) ≤ ∫ v in A*r..A,sinh (v*u) at H
  rw [chiral_sinh_integral α ht,chiral_sinh_integral α hu,div_le_div_iff₀ ht hu] at H
  change u/t*vacuumChiral α t/vacuumChiral α u≤1
  apply (div_le_one (chiral_strict hα hu)).2
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith only [H]

/-- Change of variable on any measurable positive coordinate set, with the actual
Jacobian and vacuum weight, before any loss from bounding the Jacobian. -/
theorem weighted_shift_image {α n C : ℝ} (hα : 2≤α) (hn : 0≤n) (hC : 0≤C)
    (B : Set ℝ) (hB : MeasurableSet B) (hp : B⊆Ioi 0)
    (hcap : ∀ t∈B,shiftJacobian α n t≤C) (U : ℝ → ℝ≥0∞) :
    (∫⁻ t in B,U (shiftedRadius α n t)*ENNReal.ofReal (vacuumChiral α t)) ≤
      ENNReal.ofReal C * (∫⁻ u in shiftedRadius α n '' B,U u*ENNReal.ofReal (vacuumChiral α u)) := by
  let T := shiftedRadius α n
  have ha : 0<α := by linarith
  have hpos (t : ℝ) (ht : t∈B) : 0<T t :=
    (show 0<t from hp ht).trans_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (div_nonneg hn ha.le)))
  have der (t : ℝ) (ht : t∈B) : HasDerivWithinAt T (t/T t) B t := by
    have ht0 := hp ht
    have gt : 0<t^2+n/α := add_pos_of_pos_of_nonneg (sq_pos_of_pos ht0) (div_nonneg hn ha.le)
    apply HasDerivAt.hasDerivWithinAt
    apply (((hasDerivAt_pow 2 t).add_const (n/α)).sqrt gt.ne').congr_deriv
    dsimp [T,shiftedRadius]
    have h := Real.sqrt_pos.mpr gt
    field_simp
  have mono : MonotoneOn T B := fun x hx y _ hxy =>
    Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ (hp hx).le hxy 2) _)
  have eq := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hB der mono
    (fun u => U u*ENNReal.ofReal (vacuumChiral α u))
  change _ ≤ ENNReal.ofReal C*(∫⁻ u in T '' B,U u*ENNReal.ofReal (vacuumChiral α u))
  rw [eq,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  apply ae_restrict_of_forall_mem hB
  intro t ht
  have ht0 := hp ht
  have cap := hcap t ht
  change T t/t*vacuumChiral α t/vacuumChiral α (T t)≤C at cap
  have cv := (div_le_iff₀ (chiral_strict hα (hpos t ht))).1 cap
  rw [div_mul_eq_mul_div,div_le_iff₀ ht0] at cv
  have w : vacuumChiral α t≤C*(t/T t)*vacuumChiral α (T t) := by
    rw [mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (hpos t ht)]
    linarith only [cv]
  have h := ENNReal.ofReal_le_ofReal w
  rw [ENNReal.ofReal_mul (mul_nonneg hC (div_nonneg ht0.le (hpos t ht).le)),ENNReal.ofReal_mul hC] at h
  calc
    _ ≤ U (T t)*(ENNReal.ofReal C*ENNReal.ofReal (t/T t)*ENNReal.ofReal (vacuumChiral α (T t))) := mul_le_mul_right h _
    _ = _ := by ring

noncomputable def rectangleCardyMass (α : ℝ) (B D : Set ℝ) (U : ℝ × ℝ → ℝ≥0∞) :=
  ∫⁻ x in B,(∫⁻ y in D,U (x,y)*ENNReal.ofReal (vacuumChiral α y))*ENNReal.ofReal (vacuumChiral α x)

private theorem shift_to_positive {α n C : ℝ} (hα : 2≤α) (hn : 0≤n) (hC : 0≤C)
    {B : Set ℝ} (hB : MeasurableSet B) (hp : B⊆Ioi 0)
    (hcap : ∀ t∈B,shiftJacobian α n t≤C) (U : ℝ → ℝ≥0∞) :
    (∫⁻ t in B,U (shiftedRadius α n t)*ENNReal.ofReal (vacuumChiral α t)) ≤
      ENNReal.ofReal C*(∫⁻ u in Ioi (0:ℝ),U u*ENNReal.ofReal (vacuumChiral α u)) := by
  apply (weighted_shift_image hα hn hC B hB hp hcap U).trans
  apply mul_le_mul_right
  apply lintegral_mono_set
  rintro _ ⟨t,ht,rfl⟩
  have ht0 := hp ht
  have ha : 0<α := by linarith
  exact (show 0<t from ht0).trans_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (div_nonneg hn ha.le)))

/-- Simultaneous changes of both physical momentum coordinates, with separate
Jacobian bounds for the two shifts. -/
theorem rectangle_shift_bound {α n m c d : ℝ} (hα : 2≤α) (hn : 0≤n) (hm : 0≤m)
    (hc : 0≤c) (hd : 0≤d) {B D : Set ℝ} (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hb : B⊆Ioi 0) (hD0 : D⊆Ioi 0) (h1 : ∀ t∈B,shiftJacobian α n t≤c)
    (h2 : ∀ t∈D,shiftJacobian α m t≤d) (U : ℝ × ℝ → ℝ≥0∞) :
    rectangleCardyMass α B D (fun p => U (shiftedRadius α n p.1,shiftedRadius α m p.2)) ≤
      (ENNReal.ofReal c*ENNReal.ofReal d)*rectangleCardyMass α (Ioi 0) (Ioi 0) U := by
  let S := fun t => ENNReal.ofReal (vacuumChiral α t)
  let V := fun x : ℝ => ∫⁻ y in Ioi (0:ℝ),U (x,y)*S y
  have one (x : ℝ) := shift_to_positive hα hm hd hD hD0 h2 (fun y => U (shiftedRadius α n x,y))
  have two := shift_to_positive hα hn hc hB hb h1 V
  calc
    _ ≤ ∫⁻ x in B,ENNReal.ofReal d*(V (shiftedRadius α n x)*S x) := by
      apply lintegral_mono
      intro x
      change _*S x ≤ ENNReal.ofReal d*(V (shiftedRadius α n x)*S x)
      rw [←mul_assoc]
      exact mul_le_mul_left (one x) _
    _ = ENNReal.ofReal d*(∫⁻ x in B,V (shiftedRadius α n x)*S x) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal d*(ENNReal.ofReal c*rectangleCardyMass α (Ioi 0) (Ioi 0) U) := mul_le_mul_right two _
    _ = _ := by ring

end ModularTwelve
