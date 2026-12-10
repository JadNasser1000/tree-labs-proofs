import TrialProfile
import CutHankel

namespace ModularTwelve.Cut
open Real Set Filter
open scoped Topology

noncomputable def Profile.comb (P : Profile) (d : ℝ) : Comb :=
  ⟨max d 1,one_pos.trans_le (le_max_right _ _),P.height,P.positive,P.small,P.left,P.right,P.zero⟩

noncomputable def Profile.lossConstant (P : Profile) := 16*smoothLoss (cos (π*P.height)) 0
noncomputable def Profile.real (P : Profile) (d x : ℝ) := realSeed (P.comb d) x
noncomputable def Profile.ratio (P : Profile) := 1-P.gamma/rate
noncomputable def target (P : Profile) (u d : ℝ) := P.ratio^2*d/u
noncomputable def energyScale (u d : ℝ) := u*d/3
noncomputable def trialSeed (P : Profile) (u d : ℝ) := energySeed (P.comb d) (energyScale u d)
noncomputable def trial (P : Profile) (u d E : ℝ) :=
  (trialSeed P u d E-spinTransform (trialSeed P u d) E)/2

theorem rate_pos : 0<rate := by unfold rate; positivity
theorem ratio_identity (P : Profile) : rate*P.ratio=rate-P.gamma := by
  unfold Profile.ratio; field_simp [rate_pos.ne']
theorem ratio_positive {P : Profile} (h : P.gamma<rate) : 0<P.ratio :=
  sub_pos.mpr ((div_lt_one rate_pos).mpr h)

private theorem pf (P : Profile) {d x : ℝ} (hd : 1≤d) (xe : spinEdge≤x) :
    let q := cos (π*P.height)
    let mass := potential q P.left P.right x
    let B := ∏' j,realPair (P.comb d) x j
    exp (-(d*mass)-P.lossConstant)≤B ∧ B≤exp (-(d*mass)+P.lossConstant) := by
  simpa only [Profile.comb,Profile.lossConstant,max_eq_left hd] using comb_product_quadrature (P.comb d) xe

private theorem abs_frac (X Z : ℝ) (xp : 0<X) (zp : 0<Z) : |(X-Z)/(X+Z)|≤1 := by
  rw [abs_div,abs_of_pos (add_pos xp zp),div_le_one (add_pos xp zp),abs_le]
  constructor <;> linarith only [xp,zp]

private theorem frac_monotone {a b Z : ℝ} (ap : 0<a) (ab : a≤b) (zp : 0<Z) :
    (a-Z)/(a+Z)≤(b-Z)/(b+Z) := by
  rw [div_le_div_iff₀ (add_pos ap zp) (add_pos (ap.trans_le ab) zp)]
  nlinarith only [mul_nonneg zp.le (sub_nonneg.mpr ab)]

private theorem mass_positive (A : Comb) (x : ℝ) : 0≤∏' j,realPair A x j := by
  apply tprod_nonneg
  intro j; unfold realPair; split_ifs
  · norm_num
  · rw [site_pair_factorization]; exact mul_nonneg (translated_factor_bounds _ _ (shape_cosine A).1).1
      (translated_factor_bounds _ _ (shape_cosine A).1).1

theorem trial_negative_side (P : Profile) {d x : ℝ} (xp : 0≤x) (xz : x≤P.zero) : P.real d x≤0 := by
  rw [Profile.real,real_seed_formula]
  have h : cosh (π*x)≤cosh (π*P.zero) := cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le xp)
    (mul_nonneg pi_pos.le (xp.trans xz)) (mul_le_mul_of_nonneg_left xz pi_pos.le)
  apply mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg _ (mass_positive _ _)) (by positivity)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (add_pos (cosh_pos _) (cosh_pos _)).le

theorem trial_far_envelope (P : Profile) {d x : ℝ} (hd : 1≤d) (zx : P.zero≤x) :
    |P.real d x|≤2*exp P.lossConstant*exp (-((rate-P.gamma/2)*d)*x) := by
  have xe := P.edge_lt.le.trans (P.width.le.trans (P.before_zero.le.trans zx))
  have B := (pf P hd xe).2
  have E := mul_le_mul_of_nonneg_left (P.far x zx) (zero_le_one.trans hd)
  have v := B.trans (exp_le_exp.mpr (by linarith only [E] :
    -(d*potential (cos (π*P.height)) P.left P.right x)+P.lossConstant ≤ P.lossConstant+(-((rate-P.gamma/2)*d)*x)))
  rw [exp_add] at v
  rw [Profile.real,real_seed_formula,abs_mul,abs_mul,abs_of_nonneg (mass_positive _ _),
    abs_of_pos (by positivity : 0<2/(1+cosh (π*x)))]
  have f := abs_frac _ _ (cosh_pos (π*x)) (cosh_pos (π*(P.comb d).zero))
  have U : 2/(1+cosh (π*x))≤2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [cosh_pos (π*x)])
  apply (mul_le_mul ((mul_le_of_le_one_left (mass_positive _ _) f).trans v) U (by positivity) (by positivity)).trans_eq
  ring

theorem trial_lower_on_band (P : Profile) {b : ℝ} (zb : P.zero<b) :
    ∃ C : ℝ,0<C ∧ ∀ d x : ℝ,1≤d → b≤x → C*exp (-(rate*d+π)*x)≤P.real d x := by
  let B := cosh (π*b)
  let Z := cosh (π*P.zero)
  let F := (B-Z)/(B+Z)
  have ep : 0<spinEdge := half_pos critical_slit_value.1
  have zp := ((ep.trans P.edge_lt).trans P.width).trans P.before_zero
  have zB : Z<B := cosh_strictMonoOn (mul_nonneg pi_pos.le zp.le) (mul_nonneg pi_pos.le (zp.trans zb).le) (mul_lt_mul_of_pos_left zb pi_pos)
  have fp : 0<F := div_pos (sub_pos.mpr zB) (add_pos (cosh_pos _) (cosh_pos _))
  refine ⟨F*exp (-P.lossConstant),by positivity,?_⟩
  intro d x hd bx
  let X := cosh (π*x)
  have xp := (zp.trans zb).trans_le bx
  have xb : B≤X := cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le (zp.trans zb).le) (mul_nonneg pi_pos.le xp.le) (mul_le_mul_of_nonneg_left bx pi_pos.le)
  have xe := P.edge_lt.le.trans (P.width.le.trans (P.before_zero.le.trans (zb.le.trans bx)))
  have floor := (pf P hd xe).1
  have full := potential_le_full xe (shape_cosine (P.comb d)) P.left P.right
  change potential (cos (π*P.height)) P.left P.right x≤rate*x at full
  have v := (exp_le_exp.mpr (show -P.lossConstant+ (-(rate*d)*x)≤ -(d*potential (cos (π*P.height)) P.left P.right x)-P.lossConstant by
    linarith only [mul_le_mul_of_nonneg_left full (zero_le_one.trans hd)])).trans floor
  rw [exp_add] at v
  have outer : exp (-(π*x))≤2/(1+X) := by
    rw [exp_neg,←one_div,div_le_div_iff₀ (exp_pos _) (add_pos one_pos (cosh_pos _))]
    have t := mul_nonneg pi_pos.le xp.le
    have ord := exp_le_exp.mpr (show -(π*x)≤π*x by linarith only [t])
    change 1*(1+cosh (π*x))≤2*exp (π*x)
    rw [cosh_eq]; linarith only [ord,one_le_exp t]
  rw [Profile.real,real_seed_formula]
  have B3 := mul_le_mul (mul_le_mul (frac_monotone (cosh_pos _) xb (cosh_pos (π*P.zero))) v (by positivity) (fp.le.trans (frac_monotone (cosh_pos _) xb (cosh_pos (π*P.zero))))) outer (exp_pos _).le (by
    exact mul_nonneg (fp.le.trans (frac_monotone (cosh_pos _) xb (cosh_pos (π*P.zero)))) (mass_positive _ _))
  apply le_trans _ B3
  change F*exp (-P.lossConstant)*exp (-(rate*d+π)*x) ≤ (F*(exp (-P.lossConstant)*exp (-(rate*d)*x)))*exp (-(π*x))
  rw [show -(rate*d+π)*x= -(rate*d)*x+ -(π*x) by ring,exp_add]; exact le_of_eq (by ring)

theorem trial_negative_interval (P : Profile) :
    ∃ C : ℝ,0<C ∧ ∀ d x : ℝ,1≤d → x∈Icc P.lo P.hi →
      C*exp (-((rate-3*P.gamma)*d)*x)≤ -(P.real d x) := by
  let B := cosh (π*P.hi)
  let Z := cosh (π*P.zero)
  let F := (Z-B)/(B+Z)
  let O := 2/(1+B)
  have ep : 0<spinEdge := half_pos critical_slit_value.1
  have hp := (ep.trans P.edge_lt).trans P.width
  have bZ : B<Z := cosh_strictMonoOn (mul_nonneg pi_pos.le hp.le) (mul_nonneg pi_pos.le (hp.trans P.before_zero).le) (mul_lt_mul_of_pos_left P.before_zero pi_pos)
  have fp : 0<F := div_pos (sub_pos.mpr bZ) (add_pos (cosh_pos _) (cosh_pos _))
  have op : 0<O := div_pos two_pos (add_pos one_pos (cosh_pos _))
  refine ⟨F*exp (-P.lossConstant)*O,by positivity,?_⟩
  intro d x hd xx
  let X := cosh (π*x)
  have xp := (ep.trans P.edge_lt).trans_le xx.1
  have xb : X≤B := cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le xp.le) (mul_nonneg pi_pos.le hp.le) (mul_le_mul_of_nonneg_left xx.2 pi_pos.le)
  have fc : F≤ -(X-Z)/(X+Z) := by
    have H := frac_monotone (cosh_pos _) xb (cosh_pos (π*P.zero))
    dsimp only [F]; rw [show Z-B= -(B-Z) by ring,neg_div,neg_div]; exact neg_le_neg H
  have oc : O≤2/(1+X) := div_le_div_of_nonneg_left two_pos.le (add_pos one_pos (cosh_pos _)) (by linarith only [xb])
  have G := (pf P hd (P.edge_lt.le.trans xx.1)).1
  have v := (exp_le_exp.mpr (show -P.lossConstant+ (-((rate-3*P.gamma)*d)*x)≤ -(d*potential (cos (π*P.height)) P.left P.right x)-P.lossConstant by
    linarith only [mul_le_mul_of_nonneg_left (P.near x xx) (zero_le_one.trans hd)])).trans G
  rw [exp_add] at v
  have M := mul_le_mul (mul_le_mul fc v (by positivity) (fp.le.trans fc)) oc op.le
    (mul_nonneg (fp.le.trans fc) (mass_positive _ _))
  rw [Profile.real,real_seed_formula]
  change _≤ -(( (X-Z)/(X+Z)*(∏' n,realPair (P.comb d) x n))*(2/(1+X)))
  exact (le_of_eq (by ring) : F*exp (-P.lossConstant)*O*exp (-((rate-3*P.gamma)*d)*x)≤F*(exp (-P.lossConstant)*exp (-((rate-3*P.gamma)*d)*x))*O).trans (M.trans_eq (by ring))

end ModularTwelve.Cut
