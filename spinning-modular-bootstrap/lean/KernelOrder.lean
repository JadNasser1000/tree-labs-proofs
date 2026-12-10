import BandSmoothing

namespace ModularTwelve.Cut
open Real Set Filter MeasureTheory
open scoped Topology

theorem smooth_loss_even (q t : ℝ) : smoothLoss q (-t)=smoothLoss q t := by
  simp only [smoothLoss,mul_neg,cosh_neg]

theorem smooth_loss_abs (q t : ℝ) : smoothLoss q |t|=smoothLoss q t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,smooth_loss_even]

private theorem kernel_comparison {q a b : ℝ} (qp : 0≤q) (qa : q<a) (ab : a≤b) :
    -log ((b-q)/(b+q)) ≤ -log ((a-q)/(a+q)) := by
  have ap := qp.trans_lt qa
  have p := add_pos_of_pos_of_nonneg ap qp
  have bp := add_pos_of_pos_of_nonneg (ap.trans_le ab) qp
  apply neg_le_neg (log_le_log (div_pos (sub_pos.mpr qa) p) _)
  apply (div_le_div_iff₀ p bp).mpr
  nlinarith only [mul_nonneg qp (sub_nonneg.mpr ab)]

theorem loss_antitone {q t u : ℝ} (hq : q∈Ico 0 1) (tp : 0≤t) (tu : t≤u) :
    smoothLoss q u≤smoothLoss q t :=
  kernel_comparison hq.1 (hq.2.trans_le (one_le_cosh _))
    (cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le tp) (mul_nonneg pi_pos.le (tp.trans tu)) (mul_le_mul_of_nonneg_left tu pi_pos.le))

theorem singular_antitone {t u : ℝ} (tp : 0<t) (tu : t≤u) : smoothLoss 1 u≤smoothLoss 1 t :=
  kernel_comparison zero_le_one (one_lt_cosh.mpr (mul_pos pi_pos tp).ne')
    (cosh_strictMonoOn.monotoneOn (mul_nonneg pi_pos.le tp.le) (mul_nonneg pi_pos.le (tp.le.trans tu)) (mul_le_mul_of_nonneg_left tu pi_pos.le))

theorem loss_cap {q : ℝ} (hq : q∈Ico 0 1) (t : ℝ) : smoothLoss q t≤smoothLoss q 0 := by
  rw [←smooth_loss_abs q t]; exact loss_antitone hq le_rfl (abs_nonneg _)

theorem singular_at_origin : Tendsto (smoothLoss 1) (𝓝[>] 0) atTop := by
  have cc : ContinuousAt limitingSitePair 0 := by
    unfold limitingSitePair
    apply ContinuousAt.pow
    exact (continuousAt_const.sub (by fun_prop)).div (continuousAt_const.add (by fun_prop)) (by change 1+exp (-π*|(0:ℝ)|)≠0; positivity)
  have C : Tendsto limitingSitePair (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [limitingSitePair] using cc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    have lt : exp (-π*|t|)<1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (abs_pos.mpr ht.ne'))
    change 0<((1-exp (-π*|t|))/(1+exp (-π*|t|)))^2
    exact sq_pos_of_pos (div_pos (sub_pos.mpr lt) (by positivity))
  have Z := tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp C)
  simpa only [Function.comp_def,←smooth_loss_at_one] using Z

/-- Log kernel variation at arbitrary monotone physical sites. Each crossing
of the removed interval contributes at most twice the single-factor cap. -/
theorem cut_kernel_control {q x l r : ℝ} (hq : q∈Ico 0 1) (hx : 0≤x) :
    let f := fun y => if y∈Icc l r then (0:ℝ) else kernel q x y
    ∃ V : ℝ→ℝ,(∀ a b : ℝ,0≤a → a≤b → |f b-f a|≤V b-V a) ∧
      ∀ a b : ℝ,0≤a → a≤b → V b-V a≤7*smoothLoss q 0 := by
  dsimp only
  let M := smoothLoss q 0
  let P := fun y : ℝ => smoothLoss q (max (x-y) 0)
  let Q := fun y : ℝ => smoothLoss q (max (y-x) 0)
  let R := fun y : ℝ => smoothLoss q (x+y)
  let V := fun y => P y-Q y-R y
  let L := fun y : ℝ => if l≤y then (2*M) else 0
  let U := fun y : ℝ => if r<y then (2*M) else 0
  have mp := smooth_loss_nonnegative hq 0
  have eq (y : ℝ) : kernel q x y=P y+Q y+R y-M := by
    dsimp [kernel,P,Q,R,M]
    rcases le_total x y with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),←neg_sub x y,smooth_loss_even]; ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  have dif (a b : ℝ) (ha : 0≤a) (ab : a≤b) :
      |kernel q x b-kernel q x a|≤V b-V a := by
    have A : P a≤P b := loss_antitone hq (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_left ab x))
    have B : Q b≤Q a := loss_antitone hq (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_right ab x))
    have C : R b≤R a := loss_antitone hq (add_nonneg hx ha) (by linarith only [ab])
    rw [eq,eq,abs_le]; dsimp only [V]; constructor <;> linarith only [A,B,C]
  have cap (y : ℝ) : kernel q x y≤2*M := by linarith only [loss_cap hq (x-y),loss_cap hq (x+y),show kernel q x y=smoothLoss q (x-y)+smoothLoss q (x+y) from rfl]
  have lm : Monotone L := by
    intro a b h; dsimp only [L]; split_ifs <;> linarith
  have um : Monotone U := by
    intro a b h; dsimp only [U]; split_ifs <;> linarith
  have lc (t : ℝ) : 0≤L t ∧ L t≤2*M := by dsimp only [L]; split_ifs <;> constructor <;> linarith only [mp]
  have uc (t : ℝ) : 0≤U t ∧ U t≤2*M := by dsimp only [U]; split_ifs <;> constructor <;> linarith only [mp]
  refine ⟨fun y => V y+L y+U y,?_,?_⟩
  · intro a b ha ab
    have df := dif a b ha ab
    have va := (abs_nonneg _).trans df
    have la := lm ab
    have ua := um ab
    by_cases ai : a∈Icc l r
    · by_cases bi : b∈Icc l r
      · rw [ite_eq_left ai,ite_eq_left bi,sub_self,abs_zero]; linarith only [va,la,ua]
      · have rb : r<b := lt_of_not_ge (fun br => bi ⟨ai.1.trans ab,br⟩)
        have j : U b-U a=2*M := by dsimp only [U]; rw [ite_eq_left rb,ite_eq_right (not_lt.mpr ai.2),sub_zero]
        rw [ite_eq_left ai,ite_eq_right bi,sub_zero,abs_of_nonneg (kernel_nonnegative hq _ _)]
        linarith only [cap b,va,la,j]
    · by_cases bi : b∈Icc l r
      · have al : a<l := lt_of_not_ge (fun al => ai ⟨al,ab.trans bi.2⟩)
        have j : L b-L a=2*M := by dsimp only [L]; rw [ite_eq_left bi.1,ite_eq_right al.not_ge,sub_zero]
        rw [ite_eq_right ai,ite_eq_left bi,zero_sub,abs_neg,abs_of_nonneg (kernel_nonnegative hq _ _)]
        linarith only [cap a,va,j,ua]
      · rw [ite_eq_right ai,ite_eq_right bi]; linarith only [df,la,ua]
  · intro a b _ _
    have Pp := smooth_loss_nonnegative hq (max (x-a) 0)
    have Qp := smooth_loss_nonnegative hq (max (b-x) 0)
    have Rp := smooth_loss_nonnegative hq (x+b)
    have pc := loss_cap hq (max (x-b) 0)
    have qc := loss_cap hq (max (a-x) 0)
    have rc := loss_cap hq (x+a)
    dsimp only [V,P,Q,R]; linarith only [Pp,Qp,Rp,pc,qc,rc,(lc a).1,(uc a).1,(lc b).2,(uc b).2,show M=smoothLoss q 0 from rfl]

end ModularTwelve.Cut
