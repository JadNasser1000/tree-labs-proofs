import WitnessProduct
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

namespace ModularTwelve
open Real Set Filter
open scoped Topology

private theorem pair_continuous {d : ℝ} (hd : 39≤d) (n : ℕ) :
    Continuous (fun x => detunedPair d x n) := by
  let y := spinSite d (n+1)
  let δ := (spinSite d (n+2)-y)/4
  let a := cosh (π*y)*cos (π*δ)
  let b := sinh (π*y)*sin (π*δ)
  have dp : 0<d := by linarith
  have h := spin_site_spacing dp (n+1)
  have up : √(3/d)≤1 := Real.sqrt_le_one.mpr ((div_le_one dp).2 (by linarith))
  have del : 0<δ := by dsimp [δ,y]; linarith only [h.1]
  have angle : π*δ≤π/3 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).2
    dsimp only [δ,y]; nlinarith only [mul_le_mul_of_nonneg_left (h.2.trans up) pi_pos.le,pi_pos]
  have cb : 1/2≤cos (π*δ) := by
    rw [←cos_pi_div_three]; exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) angle
  have ap : 0<a := mul_pos (cosh_pos _) (by linarith)
  change Continuous (fun x : ℝ => ((cosh (π*x)-a)^2+b^2)/((cosh (π*x)+a)^2+b^2))
  have num : Continuous (fun x : ℝ => (cosh (π*x)-a)^2+b^2) := by fun_prop
  have denom : Continuous (fun x : ℝ => (cosh (π*x)+a)^2+b^2) := by fun_prop
  exact num.div denom (fun x => (show 0<(cosh (π*x)+a)^2+b^2 by positivity).ne')

theorem detuned_product_continuous {d : ℝ} (hd : 39≤d) :
    Continuous (fun x => ∏' n,detunedPair d x n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let R := |x|+1
  let K := Icc (-R) R
  have nb : K∈𝓝 x := Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le x]) (by dsimp [R]; linarith [le_abs_self x])
  have dp : 0<d := by linarith
  let u := fun n : ℕ => 16*cosh (π*R)*exp (-(π*spinSite d (n+1)))
  have sm : Summable u := ((summable_nat_add_iff 1).2 (site_decay dp)).mul_left _
  let F := fun (n : ℕ) (z : ℝ) => detunedPair d z n-1
  have ct (n : ℕ) : Continuous (F n) := (pair_continuous hd n).sub continuous_const
  have B (n : ℕ) (z : ℝ) (hz : z∈K) : ‖F n z‖≤u n := by
    have R0 : 0≤R := by dsimp [R]; positivity
    have co : cosh (π*z)≤cosh (π*R) := by
      apply cosh_le_cosh.mpr
      rw [abs_mul,abs_mul,abs_of_nonneg pi_pos.le,abs_of_nonneg R0]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hz) pi_pos.le
    dsimp only [u,F]; rw [Real.norm_eq_abs]
    exact (detuned_pair_bounds hd z n).2.2.trans (mul_le_mul_of_nonneg_right (by linarith only [co]) (exp_pos _).le)
  have H := Summable.hasProdUniformlyOn_nat_one_add (K:=K) (f:=F) isCompact_Icc sm
    (Eventually.of_forall B) (fun n => (ct n).continuousOn)
  have eq (n z) : 1+F n z=detunedPair d z n := by dsimp [F]; ring
  simp_rw [eq] at H
  exact (H.tendstoUniformlyOn_finsetRange.continuousOn (Eventually.of_forall (fun n => (show Continuous
    (fun z => ∏ i ∈ Finset.range n,detunedPair d z i) from continuous_finsetProd _ (fun i _ => pair_continuous hd i)).continuousOn)).frequently).continuousAt nb

theorem unprojected_seed_continuous {d : ℝ} (hd : 39≤d) : Continuous (unprojectedSeed d) := by
  unfold unprojectedSeed
  exact (((Continuous.div (by fun_prop) (by fun_prop) (fun x => (add_pos (cosh_pos _) (cosh_pos _)).ne')).mul
    (detuned_product_continuous hd))).div (by fun_prop) (fun x => (sq_pos_of_pos (cosh_pos _)).ne')

/-- An unconditional integrable envelope for the unprojected seed. -/
theorem unprojected_seed_envelope {d : ℝ} (hd : 39≤d) (x : ℝ) :
    |unprojectedSeed d x| ≤ 4*exp (-(π*x)) := by
  let X := cosh (π*x)
  let Y := cosh (π*spinSite d 0)
  let D := (cosh (π*x/2))^2
  let P := ∏' n,detunedPair d x n
  have pp : 0<P := (detuned_product hd x).2
  have pu : P≤1 := (detuned_product hd x).1.tprod_le_of_prod_range_le (fun n =>
    by simpa only [Finset.prod_const_one] using (Finset.prod_le_prod₀ (s:=Finset.range n) (g:=fun _ => (1:ℝ)) (fun i _ => (detuned_pair_bounds hd x i).1.le) (fun i _ => (detuned_pair_bounds hd x i).2.1)))
  have xy : 0<X+Y := add_pos (cosh_pos _) (cosh_pos _)
  have frac : |(X-Y)/(X+Y)|≤1 := by
    rw [abs_div,abs_of_pos xy,div_le_one xy,abs_le]
    constructor <;> linarith only [show 0<X from cosh_pos _,show 0<Y from cosh_pos _]
  have ep : exp (π*x/2) ≤ 2*cosh (π*x/2) := by rw [cosh_eq]; linarith [exp_pos (-(π*x/2))]
  have sqp := pow_le_pow_left₀ (exp_pos _).le ep 2
  have en : exp (π*x)≤4*D := by
    rw [sq (exp _),←exp_add,show π*x/2+π*x/2=π*x by ring] at sqp
    dsimp only [D]; linarith only [sqp,show (2*cosh (π*x/2))^2=4*(cosh (π*x/2))^2 by ring]
  have dp : 0<D := sq_pos_of_pos (cosh_pos _)
  change |((X-Y)/(X+Y))*P/D|≤_
  rw [abs_div,abs_of_pos dp,abs_mul,abs_of_pos pp,exp_neg,←div_eq_mul_inv]
  apply (div_le_div_iff₀ dp (exp_pos _)).2
  calc
    _ ≤ 1*exp (π*x) := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) pu).trans frac) (exp_pos _).le
    _ ≤ _ := by simpa only [one_mul] using en
end ModularTwelve
