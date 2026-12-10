import TrialReal
import ShiftedMass

namespace ModularTwelve.Cut
open Real Set Filter MeasureTheory
open scoped Topology

theorem energy_seed_value (P : Profile) {u d x : ℝ} (up : 0<u) (dp : 0<d) (hx : 0≤x) :
    trialSeed P u d (energyScale u d*x^2)=P.real d x := by
  have ap : 0<energyScale u d := by unfold energyScale; positivity
  dsimp only [trialSeed,energySeed,Profile.real]; rw [mul_div_cancel_left₀ _ ap.ne',sqrt_sq hx]

theorem trial_return_envelope (P : Profile) {u d x : ℝ} (up : 0<u) (dp : 0<d) (hx : 0≤x) :
    |spinTransform (trialSeed P u d) (energyScale u d*x^2)|≤
      ((2*u/3)*transformTailConstant)*d*exp (-(rate*u*d)*x) := by
  have b := return_bound (P.comb d) (α:=energyScale u d) (by unfold energyScale; positivity) hx
  apply b.trans_eq; dsimp [rate,energyScale]; ring_nf

theorem energy_target_relation (P : Profile) {u d x : ℝ} (up : 0<u) (dp : 0<d) (rp : 0<P.ratio) (hx : 0≤x) :
    √(3*(energyScale u d*x^2)/target P u d)=u/P.ratio*x := by
  have eq : 3*(energyScale u d*x^2)/target P u d=(u/P.ratio*x)^2 := by
    dsimp [energyScale,target]; field_simp
  rw [eq,sqrt_sq (by positivity)]

theorem physical_rate (P : Profile) {u d : ℝ} (up : 0<u) (rp : 0<P.ratio) :
    (target P u d*rate+π)*(u/P.ratio)=(rate-P.gamma)*d+π*u/P.ratio := by
  rw [←ratio_identity]; unfold target; field_simp

theorem seed_bound_everywhere (P : Profile) (d x : ℝ) : |P.real d x|≤4 := by
  have B := strip_seed_decay (P.comb d) (z:=(x:ℂ)) (by norm_num)
  rw [strip_seed_real,Complex.norm_real,Real.norm_eq_abs] at B
  exact B.trans (mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg pi_pos.le (abs_nonneg _)))))

theorem projected_band (P : Profile) {b u : ℝ} (zb : P.zero<b) (uo : 1<u) :
    ∀ᶠ d : ℝ in atTop,∀ x : ℝ,b≤x → 0<trial P u d (energyScale u d*x^2) := by
  let k := rate*(u-1)/2
  let C := max ((2*u/3)*transformTailConstant) 1
  have cp : 0<C := one_pos.trans_le (le_max_right _ _)
  have kp : 0<k := div_pos (mul_pos rate_pos (sub_pos.mpr uo)) two_pos
  have bp : 0<b := (((((show 0<spinEdge from half_pos critical_slit_value.1).trans P.edge_lt).trans P.width).trans P.before_zero).trans zb)
  obtain ⟨L,lp,B⟩ := trial_lower_on_band P zb
  have dec := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (k*b) (mul_pos kp bp)).eventually_lt_const (div_pos lp cp)
  filter_upwards [dec,eventually_ge_atTop (π/k),eventually_ge_atTop (1:ℝ)] with d v big hd
  intro x bx
  have dp := zero_lt_one.trans_le hd
  have up := zero_lt_one.trans uo
  have xp := bp.trans_le bx
  have diff := (div_le_iff₀ kp).mp big
  have rank : (rate*d+π)+k*d≤rate*u*d := by dsimp [k] at diff ⊢; linarith only [diff]
  have expb : exp (-(rate*u*d)*x)≤exp (-(k*b)*d)*exp (-(rate*d+π)*x) := by
    rw [←exp_add]; apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right rank xp.le,mul_le_mul_of_nonneg_left bx (mul_nonneg kp.le dp.le)]
  have right := trial_return_envelope P up dp xp.le
  have Cr : ((2*u/3)*transformTailConstant)*d*exp (-(rate*u*d)*x)≤C*d*(exp (-(k*b)*d)*exp (-(rate*d+π)*x)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) dp.le) expb (exp_pos _).le (mul_nonneg cp.le dp.le)
  rw [rpow_one] at v
  have small := (lt_div_iff₀ cp).mp v
  have comp := mul_lt_mul_of_pos_right small (exp_pos (-(rate*d+π)*x))
  have lt : |spinTransform (trialSeed P u d) (energyScale u d*x^2)|<P.real d x :=
    (right.trans Cr).trans_lt ((by linarith only [comp] : C*d*(exp (-(k*b)*d)*exp (-(rate*d+π)*x))<L*exp (-(rate*d+π)*x)).trans_le (B d x hd bx))
  unfold trial; rw [energy_seed_value P up dp xp.le]; exact div_pos (sub_pos.mpr ((le_abs_self _).trans_lt lt)) two_pos

/-- The seed and its return separately satisfy the exact physical strict margin
at the trial's target charge. -/
theorem trial_physical_tails (P : Profile) {u : ℝ} (uo : 1<u) (rp : 0<P.ratio) :
    ∀ᶠ d : ℝ in atTop,SpinlessTail (target P u d/24) (trialSeed P u d) ∧
      SpinlessTail (target P u d/24) (spinTransform (trialSeed P u d)) := by
  let m := π*u/P.ratio
  let F := 2*exp P.lossConstant
  let C := max ((2*u/3)*transformTailConstant) 1
  have up := zero_lt_one.trans uo
  have mp : 0<m := by dsimp [m]; positivity
  have gp := P.gap
  filter_upwards [eventually_ge_atTop (2*m/P.gamma),eventually_ge_atTop (1:ℝ)] with d h hd
  have dp := zero_lt_one.trans_le hd
  have ap : 0<energyScale u d := by unfold energyScale; positivity
  have tp : 0<target P u d := by unfold target; positivity
  let k := (target P u d*rate+π)*(u/P.ratio)
  have kp : 0<k := mul_pos (add_pos (mul_pos tp rate_pos) pi_pos) (div_pos up rp)
  have small := (div_le_iff₀ gp).mp h
  have e1 : k≤(rate-P.gamma/2)*d := by dsimp only [k]; rw [physical_rate P up rp]; dsimp only [m] at small; linarith only [small]
  have e2 : k≤rate*u*d := by
    have h1 : rate-P.gamma/2≤rate*u := by linarith only [le_mul_of_one_le_right rate_pos.le uo.le,gp]
    exact e1.trans (mul_le_mul_of_nonneg_right h1 dp.le)
  let M := max F (4*exp (k*P.zero))
  have Mp : 0<M := (mul_pos (by norm_num) (exp_pos _)).trans_le (le_max_right _ _)
  have X (E : ℝ) (ee : 0≤E) : energyScale u d*(√(E/energyScale u d))^2=E := by
    rw [sq_sqrt (div_nonneg ee ap.le)]; field_simp
  have evalue (E x : ℝ) (hx : 0≤x) (en : energyScale u d*x^2=E) :
      exp (-(24*(target P u d/24)*(2*π/3)+π)*√(3*E/(24*(target P u d/24))))=exp (-k*x) := by
    rw [show 24*(target P u d/24)=target P u d by ring,←en,energy_target_relation P up dp rp hx]
    dsimp [k,rate]; congr 1; ring
  constructor
  · refine ⟨M,Mp.le,?_⟩
    intro E he
    let x := √(E/energyScale u d)
    have xp : 0≤x := sqrt_nonneg _
    have en := X E he
    rw [evalue E x xp en,←en,energy_seed_value P up dp xp]
    by_cases xz : P.zero≤x
    · exact (trial_far_envelope P hd xz).trans (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right e1 xp])) (exp_pos _).le Mp.le)
    · have moved : 4≤(4*exp (k*P.zero))*exp (-k*x) := by
        rw [mul_assoc,←exp_add]; linarith only [one_le_exp (show 0≤k*P.zero+ -k*x by nlinarith only [mul_nonneg kp.le (sub_nonneg.mpr (le_of_not_ge xz))])]
      exact (seed_bound_everywhere P d x).trans (moved.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))
  · have cp : 0<C := one_pos.trans_le (le_max_right _ _)
    refine ⟨C*d,(mul_pos cp dp).le,?_⟩
    intro E he
    let x := √(E/energyScale u d)
    have xp : 0≤x := sqrt_nonneg _
    have en := X E he
    rw [evalue E x xp en,←en]
    exact (trial_return_envelope P up dp xp).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) dp.le)
      (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right e2 xp])) (exp_pos _).le (mul_pos cp dp).le)

end ModularTwelve.Cut
