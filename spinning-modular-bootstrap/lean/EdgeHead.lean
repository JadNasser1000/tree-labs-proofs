import EdgeRemainder
import HankelTail

namespace ModularTwelve
open Real Set Filter MeasureTheory
open scoped Topology BigOperators

/-- Charge-one continuum loss evaluated in the count coordinate. -/
noncomputable def continuumLoss (x z : ℝ) := -log (sitePair x (continuousSite z) 0)

private theorem count_strict : StrictMonoOn spinCount (Ici spinEdge) := by
  intro u hu v _ h
  linarith only [(spin_count_increment hu h.le).1,sq_pos_of_pos (sub_pos.mpr h)]

private theorem zero_pair {x y : ℝ} :
    sitePair x y 0=((cosh (π*y)-cosh (π*x))/(cosh (π*y)+cosh (π*x)))^2 := by
  simp only [sitePair,mul_zero,cos_zero,sin_zero,mul_one,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
  rw [div_pow]; ring_nf

private theorem loss_right {x y : ℝ} (x0 : 0≤x) (xy : x<y) :
    -log (sitePair x y 0)=rightSiteLoss x y := by
  let X := cosh (π*x)
  let Y := cosh (π*y)
  have yx : X<Y := cosh_strictMonoOn (mul_nonneg pi_pos.le x0) (mul_nonneg pi_pos.le (x0.trans xy.le))
    (mul_lt_mul_of_pos_left xy pi_pos)
  have ax : 0<Y-X := sub_pos.mpr yx
  have ay : 0<Y+X := add_pos (cosh_pos _) (cosh_pos _)
  rw [zero_pair]
  change -log (((Y-X)/(Y+X))^2)=2*log (1+2*X/(Y-X))
  rw [show 1+2*X/(Y-X)=(Y+X)/(Y-X) by field_simp; ring,
    log_pow,log_div ax.ne' ay.ne',log_div ay.ne' ax.ne']; ring

private theorem undetuned_near (x y : ℝ) : sitePair x y 0 ≤ (π*|x-y|/2)^2 := by
  let s := π*(x-y)/2
  have C : translatedFactor (x-y) 0=(sinh s/cosh s)^2 := by
    unfold translatedFactor
    rw [mul_zero,cos_zero,show π*(x-y)=2*s by dsimp [s]; ring,cosh_two_mul]
    have eq := cosh_sq_sub_sinh_sq s
    have cp := cosh_pos s
    rw [div_pow,div_eq_div_iff] <;> try positivity
    linear_combination (cosh s^2+sinh s^2)*eq
  have H := sinh_le_mul_cosh (abs_nonneg s)
  rw [←abs_sinh,cosh_abs] at H
  have B : |sinh s/cosh s|≤|s| := by
    rw [abs_div,abs_of_pos (cosh_pos _),div_le_iff₀ (cosh_pos _)]; exact H
  have S := pow_le_pow_left₀ (abs_nonneg _) B 2
  rw [sq_abs,show |s|=π*|x-y|/2 by dsimp [s]; rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]] at S
  exact (site_pair_le_translated x y 0 (by simp)).trans (C ▸ S)

private theorem right_shift (f : ℝ → ℝ) (a : ℝ) :
    (∫ t in Ioi (0:ℝ), f (t+a)) = ∫ t in Ioi a, f t := by
  have image : (fun t : ℝ => t+a) '' Ioi 0=Ioi a := by
    ext t; constructor
    · rintro ⟨s,hs,rfl⟩; exact lt_add_of_pos_left a hs
    · intro h; exact ⟨t-a,(show (0:ℝ)<t-a from sub_pos.mpr (show a<t from h)),sub_add_cancel _ _⟩
  have d (t : ℝ) (_ : t∈Ioi 0) : HasDerivWithinAt (fun t : ℝ => t+a) 1 (Ioi 0) t :=
    ((hasDerivAt_id t).add_const a).hasDerivWithinAt
  have V := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d (add_left_injective a).injOn f
  simpa only [image,abs_one,one_smul] using V.symm

/-- Exact loss recovered by removing the continuum below the first unretained
cell. Only the value of the total continuum integral enters. -/
theorem edge_remainder_log_gain {d x w : ℝ} (hd : 39≤d) (xe : spinEdge≤x) (m : ℕ)
    (cut : x<spinSite d m) (width : spinSite d m-spinEdge≤w) (wp : 0<w)
    (total : (∫ z in Ioi (0:ℝ),continuumLoss x z)=(2*π/3)*x) :
    -log (∏' j,detunedPair d x (j+m)) ≤
      (2*π*d/3)*x+2*((m:ℝ)+7/4)*log (π*w/2) := by
  let A := (m:ℝ)+7/4
  let f := fun t => continuumLoss x (t/d)
  have dp : 0<d := by linarith only [hd]
  have ap : 0<A := by dsimp [A]; positivity
  have ep := half_pos critical_slit_value.1
  have xp : 0<x := ep.trans_le xe
  have T : (∫ t in Ioi (0:ℝ), f t)=(2*π*d/3)*x := by
    have H := integral_comp_mul_right_Ioi (continuumLoss x) 0 (inv_pos.mpr dp)
    simpa only [zero_mul,inv_inv,smul_eq_mul,total,←div_eq_mul_inv] using
      (H.trans (by rw [zero_mul,total,inv_inv,smul_eq_mul]; ring : _=(2*π*d/3)*x))
  have I : IntegrableOn f (Ioi 0) := by
    by_contra h; rw [integral_undef h] at T
    exact (show 0<(2*π*d/3)*x by positivity).ne T
  have IH := I.mono_set (show Ioc 0 A ⊆ Ioi 0 from fun _ h => h.1)
  have IT := I.mono_set (Ioi_subset_Ioi ap.le)
  have R : (∫ t in Ioi A, f t)=(∫ t in Ioi (0:ℝ),remainderPotential d x m t) := by
    rw [←right_shift]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have q : 0<(t+A)/d := div_pos (add_pos ht ap) dp
    have Y := continuous_site_spec q
    have Z := spin_site_spec dp m
    have ord := (count_strict.le_iff_le Z.1.le Y.1.le).mp (by
      rw [Y.2,Z.2]; apply (div_le_div_iff_of_pos_right dp).2; dsimp [A]; linarith only [show 0<t from ht])
    dsimp only [f,continuumLoss,remainderPotential,remainderSite]
    rw [loss_right xp.le (cut.trans_le ord)]
    congr 2; dsimp only [A]; ring
  let b := π*w/2
  have bp : 0<b := by dsimp [b]; positivity
  have atom : ∀ᵐ t : ℝ ∂volume, t≠d*spinCount x := by
    change ∀ᵐ t : ℝ ∂volume, t∉({d*spinCount x}:Set ℝ)
    exact (compl_mem_ae_iff.mpr (measure_singleton _))
  have L : A*(-2*log b)≤(∫ t in Ioc 0 A,f t) := by
    have C : IntegrableOn (fun _ : ℝ => -2*log b) (Ioc 0 A) := integrableOn_const (by simp)
    have H := setIntegral_mono_ae_restrict C IH (show (fun _ : ℝ => -2*log b) ≤ᵐ[volume.restrict (Ioc 0 A)] f by
      change ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 A), -2*log b≤f t
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [atom] with t ne
      intro ht
      let y := continuousSite (t/d)
      have Y := continuous_site_spec (div_pos ht.1 dp)
      have Z := spin_site_spec dp m
      have ord : y≤spinSite d m := (count_strict.le_iff_le Y.1.le Z.1.le).mp (by
        rw [Y.2,Z.2]; exact (div_le_div_iff_of_pos_right dp).2 ht.2)
      have neq : y≠x := by
        intro eq
        have K : spinCount x=t/d := eq ▸ Y.2
        exact ne (by rw [K]; field_simp)
      have pos : 0<sitePair x y 0 := by
        rw [zero_pair]
        apply sq_pos_of_ne_zero
        apply div_ne_zero _ (add_pos (cosh_pos _) (cosh_pos _)).ne'
        apply sub_ne_zero.mpr
        intro hh
        have eq := cosh_strictMonoOn.injOn (mul_nonneg pi_pos.le (ep.le.trans Y.1.le))
          (mul_nonneg pi_pos.le xp.le) hh
        exact neq ((mul_right_inj' pi_ne_zero).mp eq)
      have dist : |x-y|≤w := abs_le.mpr
        ⟨by linarith only [ord,width,xe],by linarith only [cut,width,Y.1]⟩
      have cap := pow_le_pow_left₀ (show 0≤π*|x-y|/2 by positivity)
        (show π*|x-y|/2≤b by dsimp [b]; linarith only [mul_le_mul_of_nonneg_left dist pi_pos.le]) 2
      have lg := log_le_log pos ((undetuned_near x y).trans cap)
      rw [log_pow] at lg
      change -2*log b≤ -log (sitePair x y 0); push_cast at lg; linarith only [lg])
    rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ap.le,smul_eq_mul] at H
    exact H
  have sum := setIntegral_union (s:=Ioc 0 A) (t:=Ioi A)
    (Set.disjoint_left.mpr (fun _ a b => (not_lt_of_ge a.2) b)) measurableSet_Ioi IH IT
  rw [Ioc_union_Ioi_eq_Ioi ap.le,T,R] at sum
  have bound := (edge_remainder_bound hd xp.le m cut).2
  dsimp only [A,b] at L
  linarith only [L,sum,bound]

end ModularTwelve
