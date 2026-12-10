import WitnessSites
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace ModularTwelve
open Real Set Filter
open scoped Topology

theorem site_decay {d : ℝ} (hd : 0<d) :
    Summable (fun n : ℕ => exp (-(π*spinSite d n))) := by
  have series := (summable_nat_add_iff 1 (f:=fun n : ℕ => ((n:ℝ)^2)⁻¹)).2
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2))
  apply (series.mul_left (24*d^2)).of_nonneg_of_le (fun _ => (exp_pos _).le)
  intro n
  let y := spinSite d n
  have H := spin_site_spec hd n
  have edge0 : 0≤spinEdge := (half_pos critical_slit_value.1).le
  have yp : 0≤y := edge0.trans H.1.le
  have U := (spin_count_increment (le_refl spinEdge) H.1.le).2
  rw [show spinCount spinEdge=0 by simp [spinCount],sub_zero,H.2] at U
  have small := (div_le_iff₀ hd).1 U
  have ys : (n:ℝ)+1≤d*y^2 := by
    change (n:ℝ)+7/4≤(y^2-spinEdge^2)/3*d at small
    nlinarith only [small,mul_nonneg hd.le (sq_nonneg spinEdge),mul_nonneg hd.le (sq_nonneg y)]
  have sqp := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1) ys 2
  have ep := Real.pow_div_factorial_le_exp y yp 4
  norm_num [Nat.factorial] at ep
  have ep' : exp y≤exp (π*y) := exp_le_exp.mpr (le_mul_of_one_le_left yp (by linarith [Real.two_le_pi]))
  have b : ((n:ℝ)+1)^2≤(24*d^2)*exp (π*y) := by
    calc
      _≤(d*y^2)^2 := sqp
      _=d^2*y^4 := by ring
      _≤d^2*(24*exp (π*y)) := mul_le_mul_of_nonneg_left (by linarith only [ep,ep']) (sq_nonneg _)
      _=_ := by ring
  change exp (-(π*y))≤24*d^2*((((n+1:ℕ):ℝ)^2)⁻¹)
  rw [exp_neg,Nat.cast_add,Nat.cast_one,←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (exp_pos _)).2 b

/-- Product of a conjugate pair of the source factors on the real b-axis. -/
noncomputable def sitePair (x y δ : ℝ) :=
  let X := cosh (π*x)
  let a := cosh (π*y)*cos (π*δ)
  let b := sinh (π*y)*sin (π*δ)
  ((X-a)^2+b^2)/((X+a)^2+b^2)

/-- The exact real quotient agrees with the norm-square of the complex site factor. -/
theorem site_pair_complex (x y δ : ℝ) :
    sitePair x y δ = Complex.normSq
      (((cosh (π*x):ℝ)-Complex.cosh (((π*y:ℝ):ℂ)+((π*δ:ℝ):ℂ)*Complex.I)) /
       ((cosh (π*x):ℝ)+Complex.cosh (((π*y:ℝ):ℂ)+((π*δ:ℝ):ℂ)*Complex.I))) := by
  rw [Complex.normSq_div]
  rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,←Complex.ofReal_cosh,
    ←Complex.ofReal_sinh,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [sitePair,Complex.normSq_apply,Complex.add_re,Complex.sub_re,Complex.add_im,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one,zero_sub]
  ring_nf

private theorem pair_bounds {y δ : ℝ} (hy : 0<y) (hδ : 0<δ) (hδ1 : δ≤1/4) (x : ℝ) :
    0<sitePair x y δ ∧ sitePair x y δ≤1 ∧
      |sitePair x y δ-1| ≤ 16*cosh (π*x)*exp (-(π*y)) := by
  let X := cosh (π*x)
  let a := cosh (π*y)*cos (π*δ)
  let b := sinh (π*y)*sin (π*δ)
  have xp : 0<X := cosh_pos _
  have py := cosh_pos (π*y)
  have ep := exp_pos (π*y)
  have angle : π*δ≤π/3 := by nlinarith only [mul_le_mul_of_nonneg_left hδ1 pi_pos.le,pi_pos]
  have cb : 1/2≤cos (π*δ) := by
    rw [←Real.cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) angle
  have eb : exp (π*y)≤2*cosh (π*y) := by rw [cosh_eq]; linarith [exp_pos (-(π*y))]
  have ab : exp (π*y)≤4*a := by dsimp only [a]; nlinarith only [mul_le_mul_of_nonneg_left cb py.le,eb]
  have ap : 0<a := by linarith
  have bp : 0<b := mul_pos (sinh_pos_iff.mpr (by positivity)) (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))
  let D := (X+a)^2+b^2
  let N := (X-a)^2+b^2
  have dp : 0<D := by dsimp [D]; positivity
  have np : 0<N := by dsimp [N]; positivity
  have gap : D-N=4*X*a := by dsimp [D,N]; ring
  have gap0 : N≤D := by nlinarith only [gap,mul_nonneg xp.le ap.le]
  change 0<N/D ∧ N/D≤1 ∧ |N/D-1|≤16*X*exp (-(π*y))
  have u := (div_le_one dp).2 gap0
  refine ⟨div_pos np dp,u,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr u),neg_sub,show 1-N/D=(D-N)/D by field_simp,gap,exp_neg]
  have a2 : a^2≤D := by dsimp only [D]; nlinarith only [sq_nonneg X,sq_nonneg b,mul_nonneg xp.le ap.le]
  calc
    4*X*a/D ≤ 4*X/a := (div_le_div_iff₀ dp ap).2 (by nlinarith only [mul_le_mul_of_nonneg_left a2 (show 0≤4*X by positivity)])
    _ ≤ 16*X/exp (π*y) := (div_le_div_iff₀ ap ep).2 (by nlinarith only [mul_le_mul_of_nonneg_left ab xp.le])
    _ = _ := by rw [div_eq_mul_inv]

noncomputable def detunedPair (d x : ℝ) (n : ℕ) :=
  let y := spinSite d (n+1)
  sitePair x y ((spinSite d (n+2)-y)/4)

theorem detuned_pair_bounds {d : ℝ} (hd : 39≤d) (x : ℝ) (n : ℕ) : 0<detunedPair d x n ∧ detunedPair d x n≤1 ∧
      |detunedPair d x n-1|≤16*cosh (π*x)*exp (-(π*spinSite d (n+1))) := by
    have dp : 0<d := by linarith
    have h := spin_site_spacing dp (n+1)
    have gap : √(3/d)≤1 := Real.sqrt_le_one.mpr ((div_le_one dp).2 (by linarith))
    exact pair_bounds ((half_pos critical_slit_value.1).trans (spin_site_spec dp _).1)
      (by linarith only [h.1]) (by linarith only [h.2,gap]) x

/-- A positive, genuinely convergent infinite product over all detuned pairs at fixed charge. -/
theorem detuned_product {d : ℝ} (hd : 39≤d) (x : ℝ) :
    Multipliable (detunedPair d x) ∧ 0 < ∏' n,detunedPair d x n := by
  have dp : 0<d := by linarith
  have B := detuned_pair_bounds hd x
  have major := ((summable_nat_add_iff 1).2 (site_decay dp)).mul_left (16*cosh (π*x))
  have sr : Summable (fun n => detunedPair d x n-1) :=
    major.of_norm_bounded (fun n => by rw [Real.norm_eq_abs]; exact (B n).2.2)
  have logs := Real.summable_log_one_add_of_summable sr
  have sl : Summable (fun n => log (detunedPair d x n)) := by
    simpa only [add_comm (1:ℝ),sub_add_cancel] using logs
  have prod := Real.hasProd_of_hasSum_log (fun n => (B n).1) sl.hasSum
  exact ⟨prod.multipliable,prod.tprod_eq ▸ exp_pos _⟩

/-- The unprojected real seed in (7.4), with its first simple site kept separate. -/
noncomputable def unprojectedSeed (d x : ℝ) :=
  let X := cosh (π*x)
  let Y := cosh (π*spinSite d 0)
  ((X-Y)/(X+Y))*(∏' n,detunedPair d x n)/(cosh (π*x/2))^2

theorem unprojected_seed_sign {d x : ℝ} (hd : 39≤d) (hx : 0≤x) :
    (0<unprojectedSeed d x ↔ spinSite d 0<x) ∧
    (unprojectedSeed d x<0 ↔ x<spinSite d 0) ∧ unprojectedSeed d (spinSite d 0)=0 := by
  have yp : 0≤spinSite d 0 := (half_pos critical_slit_value.1).le.trans (spin_site_spec (by linarith : 0<d) 0).1.le
  have prod := (detuned_product hd x).2
  have den : 0<cosh (π*x)+cosh (π*spinSite d 0) := add_pos (cosh_pos _) (cosh_pos _)
  have outer : 0<(cosh (π*x/2))^2 := sq_pos_of_pos (cosh_pos _)
  have nd (a b : ℝ) (hb : 0<b) : a/b<0 ↔ a<0 := by rw [div_lt_iff₀ hb,zero_mul]
  have nm (a b : ℝ) (hb : 0<b) : a*b<0 ↔ a<0 := by simpa using (mul_lt_mul_iff_left₀ hb : a*b<0*b ↔ a<0)
  simp only [unprojectedSeed,div_pos_iff_of_pos_right outer,mul_pos_iff_of_pos_right prod,
    div_pos_iff_of_pos_right den,sub_pos,nd _ _ outer,nm _ _ prod,
    nd _ _ den,sub_neg,sub_self,zero_div,zero_mul,and_true]
  constructor
  · rw [cosh_strictMonoOn.lt_iff_lt (mul_nonneg pi_pos.le yp) (mul_nonneg pi_pos.le hx),mul_lt_mul_iff_right₀ pi_pos]
  · rw [cosh_strictMonoOn.lt_iff_lt (mul_nonneg pi_pos.le hx) (mul_nonneg pi_pos.le yp),mul_lt_mul_iff_right₀ pi_pos]
end ModularTwelve
