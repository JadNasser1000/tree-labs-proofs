import TrialWeight
import TrialEnergy
import TrialProjection

namespace ModularTwelve.Cut
open Real Set Filter MeasureTheory
open scoped Topology

theorem seed_continuous (P : Profile) (u d : ℝ) : Continuous (trialSeed P u d) :=
  (real_seed_continuous (P.comb d)).comp (by fun_prop)

private theorem change_integrable {A : ℝ} (ap : 0<A) {G : ℝ → ℝ} (gi : IntegrableOn G (Ioi 0)) :
    IntegrableOn (fun x : ℝ => x*G (A*x^2)) (Ioi 0) := by
  have i := (integrableOn_Ioi_comp_mul_left_iff G 0 ap).mpr (by simpa using gi)
  have r := (integrableOn_Ioi_comp_rpow_iff' (fun t : ℝ => G (A*t)) (by norm_num : (2:ℝ)≠0)).mpr i
  norm_num [Real.rpow_two,smul_eq_mul] at r
  exact r

private theorem moment_integrable {k : ℝ} (kp : 0<k) :
    IntegrableOn (fun x : ℝ => x*exp (-k*x)) (Ioi 0) := by
  simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=k) (by norm_num) (by norm_num) kp

theorem projected_vacuum_positive (P : Profile) {u : ℝ} (uo : 1<u) (rp : 0<P.ratio) :
    ∀ᶠ d : ℝ in atTop, 0< -(2*π)*(∫ E in Ioi (0:ℝ),trial P u d E*spinVacWeight (target P u d/24) E) := by
  let a := P.gamma/2
  let k := rate*u-(rate-P.gamma)
  let A := 8*exp P.lossConstant
  let B := 4*max ((2*u/3)*transformTailConstant) 1
  let m := fun (v x : ℝ) => x*exp (-v*x)
  let S := A*(∫ x in Ioi (0:ℝ),m a x)
  let T := B*(∫ x in Ioi (0:ℝ),m k x)
  have ap : 0<a := half_pos P.gap
  have kp : 0<k := by dsimp only [k]; linarith only [le_mul_of_one_le_right rate_pos.le uo.le,P.gap]
  have Bp : 0<B := mul_pos (by norm_num) (one_pos.trans_le (le_max_right _ _))
  have Ap : 0<A := by dsimp [A]; positivity
  have I1 := moment_integrable ap
  have I2 := moment_integrable kp
  have up := zero_lt_one.trans uo
  have lo : 0<P.lo := (show 0<spinEdge from half_pos critical_slit_value.1).trans P.edge_lt
  have len := sub_pos.mpr P.width
  obtain ⟨L,lp,neg⟩ := trial_negative_interval P
  obtain ⟨W,wp,lower⟩ := interval_weight_lower P up rp
  let F := P.lo*L*W
  have fp : 0<F := by dsimp [F]; positivity
  let U := max S 0+max T 0+1
  have U0 : 0≤U := by dsimp [U]; positivity
  have grow := (tendsto_exp_mul_div_rpow_atTop 5 (P.gamma*P.lo) (mul_pos P.gap lo)).eventually_gt_atTop
    (U/(F*(P.hi-P.lo)))
  filter_upwards [grow,lower,trial_physical_tails P uo rp,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (48*u/P.ratio^2)] with d strong weight tails hd large
  have dp := zero_lt_one.trans_le hd
  have hD : 48≤target P u d := by
    have h := (div_le_iff₀ (sq_pos_of_pos rp)).mp large
    change 48≤P.ratio^2*d/u; apply (le_div_iff₀ up).mpr; linarith only [h]
  have Dp := (by norm_num : (0:ℝ)<48).trans_le hD
  let E := fun x : ℝ => energyScale u d*x^2
  let Z := fun x => x*trial P u d (E x)*trialWeight P u d x
  let N := F/d^4*exp (P.gamma*d*P.lo)
  let H := Icc P.lo P.hi
  let maj := fun x : ℝ => A*m a x+B*d*m k x-H.indicator (fun _ => N) x
  have enp : 0<energyScale u d := by unfold energyScale; positivity
  have proj := projected_trial_fourier Dp (seed_continuous P u d) tails.1 tails.2
  have gi := trial_vacuum_integrable hD proj.1 (negative_projection_tail tails.1 tails.2)
  have zi : IntegrableOn Z (Ioi 0) := by
    apply (change_integrable enp gi).congr_fun _ measurableSet_Ioi
    intro x _; dsimp only [Z,E,trialWeight,trial,negativeProjection]; ring
  have ci : Integrable (H.indicator (fun _ : ℝ => N)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (measure_Icc_lt_top.ne))
  have ji : IntegrableOn maj (Ioi 0) := ((I1.const_mul A).add (I2.const_mul (B*d))).sub ci.integrableOn
  have point (x : ℝ) (xp : 0<x) : 2*Z x≤maj x := by
    have wb := physical_weight_bounds P up dp rp hD xp.le
    let wt := trialWeight P u d x
    let R := spinTransform (trialSeed P u d) (E x)
    have ret : x*(-R)*wt≤ B*d*m k x := by
      have h := trial_return_envelope P up dp xp.le
      have cc : (2*u/3)*transformTailConstant≤B/4 := by dsimp [B]; linarith only [le_max_left ((2*u/3)*transformTailConstant) 1]
      have plus : 0≤B/4*d*exp (-(rate*u*d)*x) := by positivity
      have rr : -R≤B/4*d*exp (-(rate*u*d)*x) := (neg_le_abs _).trans
        (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc dp.le) (exp_pos _).le))
      have r := mul_le_mul rr wb.2 wb.1 plus
      have comb : exp (-(rate*u*d)*x)*exp ((rate-P.gamma)*d*x)≤exp (-k*x) := by
        rw [←exp_add]; apply exp_le_exp.mpr
        dsimp only [k] at kp ⊢
        nlinarith only [mul_nonneg (mul_nonneg kp.le (sub_nonneg.mpr hd)) xp.le]
      have h2 := mul_le_mul_of_nonneg_left comb (mul_nonneg Bp.le dp.le)
      dsimp only [wt,m]; nlinarith only [mul_le_mul_of_nonneg_left r xp.le,mul_le_mul_of_nonneg_left h2 xp.le]
    have seed : x*P.real d x*wt≤A*m a x-H.indicator (fun _ => N) x := by
      by_cases inside : x∈H
      · rw [Set.indicator_of_mem inside]
        have h := neg d x hd inside
        have w := weight x inside
        have product := mul_le_mul h w (by positivity) (by linarith only [h,show 0<L*exp (-((rate-3*P.gamma)*d)*x) by positivity])
        have z : (L*exp (-((rate-3*P.gamma)*d)*x))*(W/d^4*exp ((rate-2*P.gamma)*d*x)) =
            L*W/d^4*exp (P.gamma*d*x) := by
          rw [show (L*exp (-((rate-3*P.gamma)*d)*x))*(W/d^4*exp ((rate-2*P.gamma)*d*x))=
            L*W/d^4*(exp (-((rate-3*P.gamma)*d)*x)*exp ((rate-2*P.gamma)*d*x)) by ring,←exp_add]; congr 2; ring
        rw [z] at product
        have g := mul_le_mul_of_nonneg_left inside.1 (mul_nonneg P.gap.le dp.le)
        have ell := mul_le_mul_of_nonneg_left (exp_le_exp.mpr g) (show 0≤L*W/d^4 by positivity)
        have NN := mul_le_mul inside.1 (ell.trans product) (show 0≤L*W/d^4*exp (P.gamma*d*P.lo) by positivity) xp.le
        have ma : 0≤A*m a x := mul_nonneg Ap.le (mul_nonneg xp.le (exp_pos _).le)
        dsimp only [N,F,wt]; linarith only [NN,ma,show P.lo*(L*W/d^4*exp (P.gamma*d*P.lo))=P.lo*L*W/d^4*exp (P.gamma*d*P.lo) by ring,show x*(-P.real d x*trialWeight P u d x)= -(x*P.real d x*trialWeight P u d x) by ring]
      · rw [Set.indicator_of_notMem inside,sub_zero]
        by_cases far : P.zero≤x
        · have h := trial_far_envelope P hd far
          have v := mul_le_mul ((le_abs_self _).trans h) wb.2 wb.1 (by positivity)
          have comb : exp (-((rate-P.gamma/2)*d)*x)*exp ((rate-P.gamma)*d*x)≤exp (-a*x) := by
            rw [←exp_add]; apply exp_le_exp.mpr
            dsimp [a]; nlinarith only [mul_nonneg (mul_nonneg P.gap.le (sub_nonneg.mpr hd)) xp.le]
          have B2 := mul_le_mul_of_nonneg_left comb Ap.le
          dsimp only [A,m,wt] at *; nlinarith only [mul_le_mul_of_nonneg_left v xp.le,mul_le_mul_of_nonneg_left B2 xp.le]
        · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos xp.le (trial_negative_side P xp.le (le_of_not_ge far))) wb.1).trans (mul_nonneg Ap.le (mul_nonneg xp.le (exp_pos _).le))
    have eq : 2*Z x=x*P.real d x*wt+x*(-R)*wt := by
      dsimp only [Z,trial,E,wt,R]; rw [energy_seed_value P up dp xp.le]; ring
    rw [eq]; dsimp only [maj]; linarith only [ret,seed]
  have order := integral_mono_ae (zi.const_mul 2) ji (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => point x hx))
  change (∫ x in Ioi (0:ℝ),2*Z x) ≤ ∫ x in Ioi (0:ℝ), A*m a x+B*d*m k x-H.indicator (fun _ => N) x at order
  have j1 : IntegrableOn (fun x => A*m a x) (Ioi (0:ℝ)) := I1.const_mul A
  have j2 : IntegrableOn (fun x => B*d*m k x) (Ioi (0:ℝ)) := I2.const_mul (B*d)
  have j12 : IntegrableOn (fun x => A*m a x+B*d*m k x) (Ioi (0:ℝ)) := j1.add j2
  rw [integral_const_mul,integral_sub j12 ci.integrableOn,
    integral_add j1 j2,integral_const_mul,integral_const_mul,setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (show H⊆Ioi 0 from fun t ht => lo.trans_le ht.1),setIntegral_const,
    Real.volume_real_Icc_of_le P.width.le,smul_eq_mul] at order
  have largeN : U*d<(P.hi-P.lo)*N := by
    change U/(F*(P.hi-P.lo)) < exp ((P.gamma*P.lo)*d)/d^(5:ℝ) at strong
    rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,rpow_natCast] at strong
    have b := (div_lt_div_iff₀ (mul_pos fp len) (pow_pos dp 5)).mp strong
    have d4 := pow_pos dp 4
    dsimp only [N]; rw [div_mul_eq_mul_div,mul_div_assoc',lt_div_iff₀ d4]
    rw [show P.gamma*P.lo*d=P.gamma*d*P.lo by ring] at b
    nlinarith only [b,show U*d*d^4=U*d^5 by ring]
  have ub : S+d*T≤U*d := by
    dsimp [U]
    have hS := le_mul_of_one_le_right (le_max_right S 0) hd
    have hT := mul_le_mul_of_nonneg_left (le_max_left T 0) dp.le
    linarith only [hS,hT,le_max_left S 0,dp]
  have signed : (∫ x in Ioi (0:ℝ),Z x)<0 := by
    change 2*(∫ x in Ioi (0:ℝ),Z x)≤S+B*d*(∫ x in Ioi (0:ℝ),m k x)-(P.hi-P.lo)*N at order
    dsimp only [T] at ub
    linarith only [order,ub,largeN,show d*(B*(∫ x in Ioi (0:ℝ),m k x))=B*d*(∫ x in Ioi (0:ℝ),m k x) by ring]
  have sub := spin_energy_substitution enp (fun E => trial P u d E*spinVacWeight (target P u d/24) E)
  rw [←sub]
  have eq : (fun x : ℝ => x*(trial P u d (energyScale u d*x^2)*spinVacWeight (target P u d/24) (energyScale u d*x^2)))=Z :=
    funext (fun x => by dsimp only [Z,E,trialWeight]; ring)
  rw [eq]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity)) (mul_neg_of_pos_of_neg (by positivity) signed)

end ModularTwelve.Cut
