import EdgeBlock
import RealEnvelope
import LargeCharge
import Mathlib.Analysis.SumIntegralComparisons

namespace ModularTwelve
open Real MeasureTheory Set Filter
open scoped Topology BigOperators

/-- Continuous counting coordinate, started one full count unit before the first
unretained pair. Its values at the positive integers are exactly the tail sites. -/
noncomputable def remainderSite (d : ℝ) (m : ℕ) (t : ℝ) :=
  continuousSite (((m:ℝ)+7/4+t)/d)

noncomputable def rightSiteLoss (x y : ℝ) :=
  2*log (1+2*cosh (π*x)/(cosh (π*y)-cosh (π*x)))

noncomputable def remainderPotential (d x : ℝ) (m : ℕ) (t : ℝ) :=
  rightSiteLoss x (remainderSite d m t)

private theorem site_count_strict : StrictMonoOn spinCount (Ici spinEdge) := by
  intro x hx y _ hy
  have B := (spin_count_increment hx hy.le).1
  linarith only [B,sq_pos_of_pos (sub_pos.mpr hy)]

private theorem rsite_nat {d : ℝ} (hd : 0<d) (m n : ℕ) :
    remainderSite d m n=spinSite d (n+m) := by
  have A := continuous_site_spec (div_pos (show 0<(m:ℝ)+7/4+n by positivity) hd)
  have B := spin_site_spec hd (n+m)
  apply site_count_strict.injOn A.1.le B.1.le
  rw [A.2,B.2]; push_cast; ring

private theorem rsite_mono {d : ℝ} (hd : 0<d) (m : ℕ) :
    MonotoneOn (remainderSite d m) (Ici 0) := by
  intro t ht s hs ts
  have P (u : ℝ) (hu : 0≤u) := continuous_site_spec (div_pos (show 0<(m:ℝ)+7/4+u by positivity) hd)
  exact (site_count_strict.le_iff_le (P t ht).1.le (P s hs).1.le).mp (by
    rw [(P _ ht).2,(P _ hs).2]; apply (div_le_div_iff_of_pos_right hd).2; linarith only [ts])

private theorem clamp_mono {x a b : ℝ} (x0 : 0≤x) (xa : x<a) (ab : a≤b) :
    rightSiteLoss x b≤rightSiteLoss x a ∧ 0≤rightSiteLoss x b := by
  have X := cosh_pos (π*x)
  have xa' := cosh_strictMonoOn (mul_nonneg pi_pos.le x0) (mul_nonneg pi_pos.le (x0.trans xa.le))
    (mul_lt_mul_of_pos_left xa pi_pos)
  have ab' := cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le (x0.trans xa.le))
    (mul_nonneg pi_pos.le ((x0.trans xa.le).trans ab)) (mul_le_mul_of_nonneg_left ab pi_pos.le)
  have aa : 0<cosh (π*a)-cosh (π*x) := sub_pos.mpr xa'
  have bb : 0<cosh (π*b)-cosh (π*x) := sub_pos.mpr (xa'.trans_le ab')
  have Q := div_le_div_of_nonneg_left (show 0≤2*cosh (π*x) by positivity) aa
    (show cosh (π*a)-cosh (π*x)≤cosh (π*b)-cosh (π*x) by linarith only [ab'])
  have B : 0≤2*cosh (π*x)/(cosh (π*b)-cosh (π*x)) := by positivity
  unfold rightSiteLoss
  exact ⟨mul_le_mul_of_nonneg_left (log_le_log (by linarith only [B])
    (show 1+_≤1+_ by linarith only [Q])) (by norm_num),
    mul_nonneg (by norm_num) (log_nonneg (by linarith only [B]))⟩

private theorem loss_majorant {x a y : ℝ} (x0 : 0≤x) (xa : x<a) (ay : a≤y) :
    rightSiteLoss x y ≤
      (8*cosh (π*x)*cosh (π*a)/(cosh (π*a)-cosh (π*x)))*exp (-(π*y)) := by
  let X := cosh (π*x)
  let A := cosh (π*a)
  let Y := cosh (π*y)
  have xp : 0<X := cosh_pos _
  have ap : 0<A := cosh_pos _
  have yp : 0<Y := cosh_pos _
  have ax : X<A := cosh_strictMonoOn (mul_nonneg pi_pos.le x0) (mul_nonneg pi_pos.le (x0.trans xa.le))
    (mul_lt_mul_of_pos_left xa pi_pos)
  have ay' : A≤Y := cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le (x0.trans xa.le))
    (mul_nonneg pi_pos.le ((x0.trans xa.le).trans ay)) (mul_le_mul_of_nonneg_left ay pi_pos.le)
  have xy := ax.trans_le ay'
  have P := Real.log_le_sub_one_of_pos (show 0<1+2*X/(Y-X) by have := sub_pos.mpr xy; positivity)
  have A1 : 4*X/(Y-X)≤(4*X*A/(A-X))/Y := by
    have axp := sub_pos.mpr ax
    have yxp := sub_pos.mpr xy
    rw [div_div,div_le_div_iff₀ yxp (mul_pos axp yp)]
    nlinarith only [mul_nonneg (sq_nonneg X) (sub_nonneg.mpr ay')]
  have ep := exp_pos (π*y)
  have Q : exp (π*y)≤2*Y := by dsimp [Y]; rw [cosh_eq]; linarith only [exp_pos (-(π*y))]
  change 2*log (1+2*X/(Y-X))≤8*X*A/(A-X)*exp (-(π*y))
  apply (show 2*log (1+2*X/(Y-X))≤4*X/(Y-X) by rw [show 4*X/(Y-X)=2*(2*X/(Y-X)) by ring]; linarith only [P]).trans
  apply A1.trans
  rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ yp ep]
  have axp := sub_pos.mpr ax
  have R := mul_le_mul_of_nonneg_left Q (show 0≤4*X*A/(A-X) by positivity)
  exact R.trans_eq (by ring)

private theorem undetuned_le {s δ : ℝ} (hc : 0≤cos (π*δ)) :
    translatedFactor s 0≤translatedFactor s δ := by
  unfold translatedFactor
  rw [mul_zero,cos_zero,div_le_div_iff₀ (by positivity) (add_pos_of_pos_of_nonneg (cosh_pos _) hc)]
  nlinarith only [mul_nonneg (cosh_pos (π*s)).le (sub_nonneg.mpr (cos_le_one (π*δ)))]

private theorem tail_site_loss {d x : ℝ} (hd : 39≤d) (x0 : 0≤x) (j : ℕ) (xy : x<spinSite d (j+1)) :
    -log (detunedPair d x j) ≤ rightSiteLoss x (spinSite d (j+1)) := by
  let y := spinSite d (j+1)
  let δ := (spinSite d (j+2)-y)/4
  let X := cosh (π*x)
  let Y := cosh (π*y)
  have xp : 0<X := cosh_pos _
  have yp : 0<Y := cosh_pos _
  have yx : X<Y := cosh_strictMonoOn (mul_nonneg pi_pos.le x0) (mul_nonneg pi_pos.le (x0.trans xy.le))
    (mul_lt_mul_of_pos_left xy pi_pos)
  have dp : 0<d := by linarith
  have sp := spin_site_spacing dp (j+1)
  have up : √(3/d)≤1 := sqrt_le_one.mpr ((div_le_one dp).2 (by linarith))
  have hc : 0≤cos (π*δ) := by
    apply cos_nonneg_of_mem_Icc; dsimp [δ,y]; constructor
    · nlinarith only [mul_pos pi_pos sp.1,pi_pos]
    · nlinarith only [mul_le_mul_of_nonneg_left (sp.2.trans up) pi_pos.le,pi_pos]
  have K := mul_le_mul (undetuned_le (s:=x-y) hc) (undetuned_le (s:=x+y) hc)
    (translated_factor_bounds _ 0 (by simp)).1 (translated_factor_bounds _ _ hc).1
  rw [←site_pair_factorization,←site_pair_factorization] at K
  change sitePair x y 0≤detunedPair d x j at K
  have eq : sitePair x y 0=((Y-X)/(Y+X))^2 := by
    simp only [sitePair,mul_zero,cos_zero,sin_zero,mul_one,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
    dsimp only [X,Y]; rw [div_pow]; ring_nf
  have e1 : 0<Y-X := sub_pos.mpr yx
  have e2 : 0<Y+X := add_pos yp xp
  rw [eq] at K
  have L := log_le_log (sq_pos_of_pos (div_pos e1 e2)) K
  rw [Real.log_pow,Real.log_div e1.ne' e2.ne'] at L
  change _≤2*log (1+2*X/(Y-X))
  rw [show 1+2*X/(Y-X)=(Y+X)/(Y-X) by field_simp; ring,Real.log_div e2.ne' e1.ne']
  norm_num only [Nat.cast_ofNat] at L
  linarith only [L]

/-- The remaining infinite string of detuned pairs is bounded below by a true
continuum tail integral, uniformly with no discretization prefactor. -/
theorem edge_remainder_bound {d x : ℝ} (hd : 39≤d) (x0 : 0≤x) (m : ℕ) (cut : x<spinSite d m) :
    IntegrableOn (remainderPotential d x m) (Ioi 0) ∧
    -log (∏' j,detunedPair d x (j+m)) ≤ ∫ t in Ioi (0:ℝ), remainderPotential d x m t := by
  have dp : 0<d := by linarith
  let f := remainderPotential d x m
  have at0 : remainderSite d m 0=spinSite d m := by simpa using rsite_nat dp m 0
  have above {t : ℝ} (tp : 0≤t) : spinSite d m≤remainderSite d m t := by
    rw [←at0]; exact rsite_mono dp m (show (0:ℝ)∈Ici 0 by simp) tp tp
  have anti : AntitoneOn f (Ici 0) := fun t ht s hs ts =>
    (clamp_mono x0 (cut.trans_le (above ht)) (rsite_mono dp m ht hs ts)).1
  have nn (t : ℝ) (tp : 0≤t) : 0≤f t := (clamp_mono x0 cut (above tp)).2
  have sum := ((summable_nat_add_iff m).2 (site_decay dp)).mul_left
    (8*cosh (π*x)*cosh (π*spinSite d m)/(cosh (π*spinSite d m)-cosh (π*x)))
  have fs : Summable (fun n : ℕ => f n) := by
    apply sum.of_nonneg_of_le (fun n : ℕ => nn n (Nat.cast_nonneg n))
    intro n; change rightSiteLoss x (remainderSite d m n) ≤ _
    have cut' := above (Nat.cast_nonneg n)
    rw [rsite_nat dp] at cut' ⊢
    exact loss_majorant x0 cut cut'
  have fint := anti.integrableOn_Ioi_zero_of_summable fs (fun t ht => nn t ht.le)
  have SS := (summable_nat_add_iff 1).2 fs
  have logs := detuned_log_sum hd x
  have S := (summable_nat_add_iff m).2 logs.1
  have J : (∑' n, -log (detunedPair d x (n+m))) ≤ ∫ t in Ioi (0:ℝ), f t := by
    apply (S.tsum_le_tsum _ SS).trans (anti.tsum_add_one_le_integral fint (fun t ht => nn t ht.le))
    intro n
    change _≤rightSiteLoss x (remainderSite d m ((n+1:ℕ):ℝ))
    have cut' := above (Nat.cast_nonneg (n+1))
    rw [rsite_nat dp] at cut' ⊢
    rw [show n+1+m=n+m+1 by omega] at cut' ⊢
    exact tail_site_loss hd x0 (n+m) (cut.trans_le cut')
  have pos (n : ℕ) := (detuned_pair_bounds hd x (n+m)).1
  have sl : Summable (fun n : ℕ => log (detunedPair d x (n+m))) := by simpa only [neg_neg] using S.neg
  have E := Real.rexp_tsum_eq_tprod pos sl
  refine ⟨fint,?_⟩
  rw [←E,Real.log_exp]
  simpa only [tsum_neg] using J

theorem full_product_split (d x : ℝ) (m : ℕ) (hd : 39≤d) :
    fullRealProduct d x=edgeBlock m d x*(∏' n,detunedPair d x (n+m)) := by
  have S := (summable_nat_add_iff m).2 (detuned_log_sum hd x).1
  have sl : Summable (fun n : ℕ => log (detunedPair d x (n+m))) := by simpa only [neg_neg] using S.neg
  have P := (Real.multipliable_of_summable_log (fun n => (detuned_pair_bounds hd x (n+m)).1) sl).prod_mul_tprod_nat_mul'
  change _ * (∏' n,detunedPair d x n) = (_ * ∏ n ∈ Finset.range m,detunedPair d x n)*_
  rw [mul_assoc,P]
  rfl

end ModularTwelve
