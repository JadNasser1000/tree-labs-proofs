import CutProduct
import HoleMass
import OffsetMesh

namespace ModularTwelve.Cut
open Real Set Filter MeasureTheory
open scoped Topology

private theorem transport_integrable {g : ℝ → ℝ} (gi : IntegrableOn (fun y => density y*g y) (Ioi spinEdge)) :
    IntegrableOn (fun t => g (continuousSite t)) (Ioi (0:ℝ)) := by
  let ρ := fun y : ℝ => (2/3:ℝ)*edgeInverse y
  have cc : Continuous ρ := density_continuous
  have strict : StrictMonoOn spinCount (Ici spinEdge) := by
    intro a ha b _ ab
    linarith only [(spin_count_increment ha ab.le).1,sq_pos_of_pos (sub_pos.mpr ab)]
  have zero : spinCount spinEdge=0 := by simp [spinCount]
  have pos (y : ℝ) (hy : spinEdge<y) : 0<spinCount y := zero ▸ strict (le_refl spinEdge) hy.le hy
  have inv (y : ℝ) (hy : spinEdge<y) : continuousSite (spinCount y)=y := by
    obtain ⟨ey,eq⟩ := continuous_site_spec (pos y hy)
    exact strict.injOn ey.le hy.le eq
  have im : spinCount '' Ioi spinEdge=Ioi 0 := by
    ext t
    constructor
    · rintro ⟨y,hy,rfl⟩; exact pos y hy
    · intro ht; exact ⟨_,(continuous_site_spec ht).1,(continuous_site_spec ht).2⟩
  have deriv (y : ℝ) (_ : y∈Ioi spinEdge) : HasDerivWithinAt spinCount (ρ y) (Ioi spinEdge) y :=
    (intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable (μ:=volume) spinEdge y)
      (cc.stronglyMeasurableAtFilter _ _) cc.continuousAt).hasDerivWithinAt
  have cv := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi deriv
    (strict.injOn.mono Ioi_subset_Ici_self) (fun t => g (continuousSite t))
  rw [im] at cv
  apply cv.mpr
  apply gi.congr_fun _ measurableSet_Ioi
  intro y hy; change ρ y*g y=|ρ y| • g (continuousSite (spinCount y))
  rw [abs_of_nonneg (show 0≤ρ y from (density_bounds (le_of_lt hy)).1),smul_eq_mul,inv y hy]

private theorem count_strict : StrictMonoOn spinCount (Ici spinEdge) := by
  intro a ha b _ ab
  linarith only [(spin_count_increment ha ab.le).1,sq_pos_of_pos (sub_pos.mpr ab)]

private theorem sites_mono : Monotone continuousSite := by
  intro s t st
  by_cases p : 0<s
  · have sp := continuous_site_spec p
    have tp := continuous_site_spec (p.trans_le st)
    apply (count_strict.le_iff_le sp.1.le tp.1.le).mp
    simpa only [sp.2,tp.2] using st
  · simp only [continuousSite,dite_eq_right p]; split_ifs with h
    · exact (Classical.choose_spec (spin_quantile_exists h).exists).1.le
    · exact le_rfl

theorem shape_cosine (A : Comb) : cos (π*A.height)∈Ico 0 1 := by
  have H := A.small
  have P := A.positive
  refine ⟨cos_nonneg_of_mem_Icc ⟨by nlinarith only [mul_pos pi_pos P,pi_pos],
    by nlinarith only [mul_le_mul_of_nonneg_left H pi_pos.le,pi_pos]⟩,?_⟩
  simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi (x:=0) le_rfl
    (by nlinarith only [mul_le_mul_of_nonneg_left H pi_pos.le,pi_pos] : π*A.height≤π) (mul_pos pi_pos P)

private theorem factor_loss (A : Comb) (x : ℝ) (n : ℕ) :
    realPair A x n=exp (-retained (cos (π*A.height)) A.left A.right x (spinSite A.d n)) := by
  let q := cos (π*A.height)
  let y := spinSite A.d n
  have hq := shape_cosine A
  have eq (u : ℝ) : exp (-smoothLoss q u)=translatedFactor u A.height := by
    unfold smoothLoss translatedFactor; rw [neg_neg,exp_log]
    exact div_pos (sub_pos.mpr (hq.2.trans_le (one_le_cosh _))) (add_pos_of_pos_of_nonneg (cosh_pos _) hq.1)
  unfold realPair retained; split_ifs
  · simp
  · rw [site_pair_factorization]; change _=exp (-(smoothLoss q (x-y)+smoothLoss q (x+y)))
    rw [neg_add_rev,exp_add,eq,eq,mul_comm]

/-- Two-sided log control for the actual infinite, detuned product with a hole.
Its quantiles have count n+7/4, i.e. the three-quarter mesh with its first term omitted. -/
theorem comb_product_quadrature (A : Comb) {x : ℝ} (hx : spinEdge≤x) :
    let q := cos (π*A.height)
    let U := potential q A.left A.right x
    let B := ∏' n,realPair A x n
    exp (-(A.d*U)-16*smoothLoss q 0)≤B ∧ B≤exp (-(A.d*U)+16*smoothLoss q 0) := by
  let q := cos (π*A.height)
  let M := smoothLoss q 0
  let f := retained q A.left A.right x
  let Y := fun t : ℝ => continuousSite (t/A.d)
  have y0 (t : ℝ) : 0≤Y t := by
    have ep : 0<spinEdge := half_pos critical_slit_value.1
    by_cases tp : 0<t/A.d
    · exact ep.le.trans (continuous_site_spec tp).1.le
    · simpa only [Y,continuousSite,dite_eq_right tp] using ep.le
  have ym : Monotone Y := fun a b h => sites_mono (div_le_div_of_nonneg_right h A.dp.le)
  have hq := shape_cosine A
  have mass := transport_integrable (retained_integrable hx hq A.left A.right)
  let g := fun t => f (continuousSite t)
  have gi : IntegrableOn (fun t => f (Y t)) (Ioi 0) := by
    have I := (integrableOn_Ioi_comp_mul_left_iff g 0 (inv_pos.mpr A.dp)).mpr (by simpa [g,f] using mass)
    simpa only [Y,g,div_eq_mul_inv,mul_comm] using I
  have ev : (∫ t in Ioi (0:ℝ),f (Y t))=A.d*potential q A.left A.right x := by
    have I := integral_comp_mul_left_Ioi g 0 (inv_pos.mpr A.dp)
    simp only [inv_inv,mul_zero,smul_eq_mul] at I
    dsimp only [potential]
    rw [←count_transport]; change _=A.d*(∫ t in Ioi (0:ℝ),g t)
    simpa only [Y,g,div_eq_mul_inv,mul_comm] using I
  obtain ⟨V,inc,cap⟩ := cut_kernel_control (l:=A.left) (r:=A.right) hq ((half_pos critical_slit_value.1).le.trans hx)
  have R := controlled_offset_quadrature (θ:=3/4) (by constructor <;> norm_num) gi
    (fun t _ => (retained_range hq A.left A.right x (Y t)).1)
    (V:=fun t => V (Y t)) (C:=7*M) (fun a b _ ab => inc _ _ (y0 a) (ym ab))
    (fun t ht => cap _ _ (y0 0) (ym ht))
  let loss := fun n : ℕ => f (Y ((n:ℝ)+3/4))
  have site (n : ℕ) : Y (((n+1:ℕ):ℝ)+3/4)=spinSite A.d n := by
    let t := ((n:ℝ)+7/4)/A.d
    have dp := A.dp
    have tp : 0<t := div_pos (by positivity) dp
    have H := continuous_site_spec tp
    have J := spin_site_spec dp n
    have arg : (((n+1:ℕ):ℝ)+3/4)/A.d=t := by dsimp only [t]; push_cast; ring
    dsimp only [Y]; rw [arg]; exact count_strict.injOn H.1.le J.1.le (H.2.trans J.2.symm)
  have sm : Summable loss := R.1
  have tail : Summable (fun n : ℕ => loss (n+1)) := (summable_nat_add_iff 1).mpr sm
  have add := sm.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at add
  have val : (∏' n,realPair A x n)=exp (-(∑' n : ℕ,loss (n+1))) := by
    have pt (n : ℕ) : realPair A x n=exp (-loss (n+1)) := by rw [factor_loss]; dsimp only [loss]; rw [site]
    simp_rw [pt]
    have L : Summable (fun n : ℕ => log (exp (-loss (n+1)))) := by simpa only [log_exp] using tail.neg
    rw [←Real.rexp_tsum_eq_tprod (fun n : ℕ => exp_pos (-loss (n+1))) L]
    simp only [log_exp,tsum_neg]
  have bound := abs_le.mp R.2
  have first := retained_range hq A.left A.right x (Y (0+3/4))
  change 0≤loss 0 ∧ loss 0≤2*M at first
  rw [ev] at bound
  change -(2*(7*M))≤(∑' n,loss n)-A.d*potential q A.left A.right x ∧ _ at bound
  dsimp only
  rw [val]; constructor <;> apply exp_le_exp.mpr <;> linarith only [bound.1,bound.2,first.1,first.2,add,show 0≤M from smooth_loss_nonnegative hq 0]

end ModularTwelve.Cut
