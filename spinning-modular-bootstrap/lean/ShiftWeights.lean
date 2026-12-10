import DiskBarrier

namespace ModularTwelve
open Real MeasureTheory Set
open scoped BigOperators

noncomputable def shiftedRadius (α n t : ℝ) := √(t^2+n/α)
noncomputable def shiftJacobian (α n t : ℝ) :=
  let u := shiftedRadius α n t
  (u/t)*vacuumChiral α t/vacuumChiral α u

private theorem sinh_linear {k t u : ℝ} (hk : 0≤k) (ht : 0<t) (hu : t≤u) :
    u*sinh (k*t) ≤ t*sinh (k*u) := by
  have integ (a : ℝ) (ha : 0<a) : (∫ v in (0:ℝ)..k,cosh (v*a))=sinh (k*a)/a := by
    have der (v : ℝ) : HasDerivAt (fun z : ℝ => sinh (z*a)/a) (cosh (v*a)) v := by
      apply ((((hasDerivAt_id v).mul_const a).sinh).div_const a).congr_deriv
      simp [ha.ne']
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => der v)
      ((show Continuous (fun v : ℝ => cosh (v*a)) by fun_prop).intervalIntegrable 0 k)
  have H := intervalIntegral.integral_mono_on (μ:=volume) hk
    ((show Continuous (fun v : ℝ => cosh (v*t)) by fun_prop).intervalIntegrable 0 k)
    ((show Continuous (fun v : ℝ => cosh (v*u)) by fun_prop).intervalIntegrable 0 k)
    (fun v hv => cosh_strictMonoOn.monotoneOn (mul_nonneg hv.1 ht.le) (mul_nonneg hv.1 (ht.le.trans hu))
      (mul_le_mul_of_nonneg_left hu hv.1))
  rw [integ _ ht,integ _ (ht.trans_le hu), div_le_div_iff₀ ht (ht.trans_le hu)] at H
  linarith only [H]

private theorem sinh_exponential {x y : ℝ} (h : x≤y) : sinh x ≤ exp (x-y)*sinh y := by
  rw [sinh_eq,sinh_eq,mul_div_assoc',mul_sub,←exp_add,←exp_add]
  rw [sub_add_cancel]
  linarith only [Real.exp_le_exp.mpr (show x-y+-y≤-x by linarith)]

private theorem jacobian_exp {α n t : ℝ} (hα : 100≤α) (hn : 1≤n) (ht : 0<t) (ht1 : t≤1) :
    shiftJacobian α n t ≤ exp (-(11/2)*√n) := by
  let u := shiftedRadius α n t
  let A := 4*π*α
  let r := √(1-1/α)
  let P := A*(1+r)/2
  let M := A*(1-r)/2
  have hα0 : 0<α := by linarith
  have hA : 0<A := by dsimp [A]; positivity
  have hn0 : 0<n := by linarith
  have hr2 : r^2=1-1/α := Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hα0).2 (by linarith)))
  have hr0 : 0≤r := sqrt_nonneg _
  have hr1 : r<1 := (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by linarith [one_div_pos.mpr hα0])
  have hr9 : 9/10≤r := by
    apply Real.le_sqrt_of_sq_le
    have h := (div_le_iff₀ hα0).2 (by linarith : 1≤(1/100)*α)
    linarith only [h]
  have hP : 0<P := by dsimp [P]; positivity
  have hM : 0<M := div_pos (mul_pos hA (sub_pos.mpr hr1)) (by norm_num)
  have un : u^2=t^2+n/α := Real.sq_sqrt (by positivity)
  have u0 : 0<u := Real.sqrt_pos.2 (by positivity)
  have tu : t≤u := Real.le_sqrt_of_sq_le (by linarith [div_pos hn0 hα0])
  have fact (v : ℝ) : vacuumChiral α v=2*sinh (P*v)*sinh (M*v) := by
    change cosh (A*v)-cosh ((A-A*(1-r))*v)=_
    rw [show A*v=P*v+M*v by dsimp [P,M]; ring,
      show (A-A*(1-r))*v=P*v-M*v by dsimp [P,M]; ring,cosh_add,cosh_sub]
    ring
  have jac : shiftJacobian α n t ≤ exp (P*t-P*u) := by
    change (u/t)*vacuumChiral α t/vacuumChiral α u ≤ _
    rw [fact,fact]
    have hsp := sinh_pos_iff.2 (mul_pos hP u0)
    have hsm := sinh_pos_iff.2 (mul_pos hM u0)
    have hsmt := sinh_pos_iff.2 (mul_pos hM ht)
    have e := sinh_exponential (mul_le_mul_of_nonneg_left tu hP.le)
    have lin := sinh_linear hM.le ht tu
    have both := mul_le_mul lin e (sinh_pos_iff.2 (mul_pos hP ht)).le (mul_nonneg ht.le hsm.le)
    apply (div_le_iff₀ (by positivity)).2
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    linarith only [both]
  apply jac.trans (Real.exp_le_exp.2 _)
  have rn : 1≤√n := Real.one_le_sqrt.2 hn
  have rns := Real.sq_sqrt hn0.le
  have up : u≤(21/20)*√n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [un,mul_pow,rns]
    have h := (div_le_iff₀ hα0).2 (show n≤(n/100)*α by nlinarith only [mul_nonneg hn0.le (sub_nonneg.mpr hα)])
    nlinarith only [h,hn,pow_le_one₀ ht.le ht1 (n:=2)]
  have sum : u+t≤41/20*√n := by linarith
  have pi3 : 3≤π := by
    have z := Real.sin_le (show 0≤π/6 by positivity)
    rw [Real.sin_pi_div_six] at z
    linarith
  have rate : (11/2)*√n*(u+t) ≤ P*(u-t)*(u+t) := by
    have e : (u-t)*(u+t)=n/α := by nlinarith only [un]
    rw [mul_assoc P,e]
    have left := mul_le_mul_of_nonneg_left sum (show 0≤11/2*√n by positivity)
    have bnd : P*(n/α)=2*π*(1+r)*n := by dsimp [P,A]; field_simp; ring
    rw [bnd]
    have B := mul_le_mul pi3 (show 19/10≤1+r by linarith) (by norm_num) pi_pos.le
    have Bn := mul_le_mul_of_nonneg_right B hn0.le
    nlinarith only [left,Bn,hn0,rns]
  have K := (le_of_mul_le_mul_right rate (by positivity : 0<u+t))
  linarith only [K]

/-- Pointwise majorant telescoping in n. It is uniform in the physical coordinate
t, including the approach to the axis, and in every sufficiently large central charge. -/
theorem shift_weight_majorant {α n t : ℝ} (hα : 100≤α) (hn : 1≤n) (ht : 0<t) (ht1 : t≤1) :
    shiftJacobian α n t ≤ (1/105)*(1/n-1/(n+1)) := by
  have hn0 : 0<n := by linarith
  have hroot := Real.sqrt_pos.2 hn0
  have hr1 := Real.one_le_sqrt.2 hn
  have hlog := Real.log_le_sub_one_of_pos hroot
  have hl : log n=2*log (√n) := by
    calc
      _ = log ((√n)^2) := by rw [Real.sq_sqrt hn0.le]
      _ = _ := by rw [Real.log_pow]; norm_num
  have e : -(11/2)*√n ≤ -(11/2)-2*log n := by linarith only [hr1,hlog,hl]
  have hex : (210:ℝ)≤exp (11/2) := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1+11/256)
      (show 1+11/256 ≤ exp (11/256) by linarith only [Real.add_one_le_exp (11/256)]) 128
    rw [←Real.exp_nat_mul] at H
    norm_num at H
    exact (by norm_num : (210:ℝ)≤(1+11/256)^128).trans (by convert H using 1; norm_num)
  have C : exp (-(11/2)) ≤ 1/210 := by rw [exp_neg,one_div]; exact inv_anti₀ (by norm_num) hex
  have product : exp (-(11/2)-2*log n)=exp (-(11/2))/n^2 := by
    rw [exp_sub,←show log (n^2)=2*log n by rw [Real.log_pow]; norm_num,Real.exp_log (by positivity)]
  apply (jacobian_exp hα hn ht ht1).trans ((exp_le_exp.2 e).trans _)
  rw [product]
  refine (div_le_div_of_nonneg_right C (sq_nonneg n)).trans ?_
  have hnp : 0<n+1 := by positivity
  field_simp
  linarith

/-- The sum of the true coordinate suprema is below the contraction budget.
The cutoff α≥100 is absolute, as required for the large-c gap. -/
theorem summed_shift_weights {α : ℝ} (hα : 100≤α) :
    let Q := fun j : ℕ => sSup ((shiftJacobian α ((j:ℝ)+1)) '' Ioc (0:ℝ) 1)
    Summable Q ∧ (∑' j,Q j) < 1/100 := by
  let Q := fun j : ℕ => sSup ((shiftJacobian α ((j:ℝ)+1)) '' Ioc (0:ℝ) 1)
  let B := fun j : ℕ => (1/105:ℝ)*(1/((j:ℝ)+1)-1/(((j:ℝ)+1)+1))
  have bound (j : ℕ) (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) :
      shiftJacobian α ((j:ℝ)+1) t ≤ B j := shift_weight_majorant hα (by have := Nat.cast_nonneg (α:=ℝ) j; linarith) ht.1 ht.2
  have ub (j : ℕ) : Q j ≤ B j :=
    csSup_le ((nonempty_Ioc.mpr zero_lt_one).image _) (by rintro _ ⟨t,ht,rfl⟩; exact bound j t ht)
  have nonneg (j : ℕ) : 0≤Q j := by
    have e := le_csSup (s:=shiftJacobian α ((j:ℝ)+1) '' Ioc (0:ℝ) 1)
      (show BddAbove _ from ⟨B j,by rintro _ ⟨t,ht,rfl⟩; exact bound j t ht⟩)
      (mem_image_of_mem _ (show (1:ℝ)∈Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩))
    apply le_trans _ e
    dsimp [shiftJacobian]
    exact div_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) zero_le_one)
      (physical_chiral_nonneg (by linarith) _)) (physical_chiral_nonneg (by linarith) _)
  have partialBound (N : ℕ) : ∑ i ∈ Finset.range N, Q i ≤ (1/105:ℝ)*(1-1/((N:ℝ)+1)) := by
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      apply (add_le_add ih (ub n)).trans_eq
      dsimp [B]; ring
  have cap (N : ℕ) : ∑ i ∈ Finset.range N,Q i ≤ (1/105:ℝ) := by
    apply (partialBound N).trans
    apply mul_le_of_le_one_right (by norm_num)
    exact sub_le_self _ (by positivity)
  exact ⟨summable_of_sum_range_le nonneg cap,(Real.tsum_le_of_sum_range_le nonneg cap).trans_lt (by norm_num)⟩

end ModularTwelve
