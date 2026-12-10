import SiteTransport

namespace ModularTwelve.Cut
open Real Set Filter MeasureTheory
open scoped Topology

theorem smooth_loss_nonnegative {q : ℝ} (hq : q∈Ico 0 1) (t : ℝ) : 0≤smoothLoss q t := by
  have a := one_le_cosh (π*t)
  have p : 0<cosh (π*t)+q := add_pos_of_pos_of_nonneg (cosh_pos _) hq.1
  exact neg_nonneg.mpr (log_nonpos (div_nonneg (by linarith only [a,hq.2]) p.le)
    ((div_le_one p).mpr (by linarith only [hq.1])))

private theorem away (x : ℝ) : ∀ᵐ y : ℝ ∂volume, x-y≠0 ∧ x+y≠0 := by
  have A (u : ℝ) : ∀ᵐ y : ℝ ∂volume,y∉({u}:Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [A x,A (-x)] with y n m
  constructor <;> intro e
  · exact n (show y=x by linarith only [e])
  · exact m (show y= -x by linarith only [e])

theorem kernel_nonnegative {q : ℝ} (hq : q∈Ico 0 1) (x y : ℝ) : 0≤kernel q x y :=
  add_nonneg (smooth_loss_nonnegative hq _) (smooth_loss_nonnegative hq _)

theorem smooth_band_integrable {x q : ℝ} (hx : spinEdge≤x) (hq : q∈Ico 0 1) :
    IntegrableOn (fun y => density y*kernel q x y) (Ioi spinEdge) := by
  apply (singular_band_integrable hx).mono' (Measurable.aestronglyMeasurable (density_continuous.measurable.mul (by unfold kernel smoothLoss; fun_prop)))
  filter_upwards [ae_restrict_of_ae (away x),ae_restrict_mem (μ:=volume) (s:=Ioi spinEdge) measurableSet_Ioi] with y n hy
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (mul_nonneg (density_bounds (le_of_lt hy)).1 (kernel_nonnegative hq _ _))]
  apply mul_le_mul_of_nonneg_left _ (density_bounds (le_of_lt hy)).1
  exact add_le_add (smooth_loss_order hq n.1).2 (smooth_loss_order hq n.2).2

theorem smoothing_uniform_on_band {ε : ℝ} (ep : 0<ε) :
    ∃ η : ℝ,0<η ∧ η≤1/3 ∧ ∀ x : ℝ,spinEdge≤x →
      (2*π/3-ε)*x ≤ ∫ y in Ioi spinEdge,density y*kernel (cos (π*η)) x y := by
  have edge : 0<spinEdge := half_pos critical_slit_value.1
  let K := (2/3:ℝ)*(1+1/spinEdge)
  have kp : 0<K := by dsimp [K]; positivity
  have strict {t : ℝ} (ht : 0<t) (hu : t≤1) : cos (π*t)<1 := by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi (x:=0) le_rfl (mul_le_of_le_one_right pi_pos.le hu) (mul_pos pi_pos ht)
  have coslim : Tendsto (fun η : ℝ => cos (π*η)) (𝓝[>] 0) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((show Continuous (fun η : ℝ => cos (π*η)) by fun_prop).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)),?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with η h
    exact strict h.1 h.2.le
  have small := (detuning_weighted_error.comp coslim).eventually_lt_const (show 0<ε/(2*K) by positivity)
  obtain ⟨η,hη,H⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,t∈Ioo 0 (1/3:ℝ) from Ioo_mem_nhdsGT (by norm_num)).and small).exists
  let q := cos (π*η)
  have qp : q∈Ico 0 1 := ⟨cos_nonneg_of_mem_Icc ⟨by linarith only [mul_pos pi_pos hη.1,pi_pos],
    by nlinarith only [mul_lt_mul_of_pos_left hη.2 pi_pos,pi_pos]⟩,strict hη.1 (by linarith only [hη.2])⟩
  let J := fun t : ℝ => smoothLoss 1 t-smoothLoss q t
  let F := fun t : ℝ => (1+|t|)*J t
  have fi : Integrable F := by
    apply weighted_singular_integrable.mono' (Measurable.aestronglyMeasurable (by unfold F J smoothLoss; fun_prop))
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ:=volume) (0:ℝ))] with t ht
    obtain ⟨l,u⟩ := smooth_loss_order qp (show t≠0 from ht)
    dsimp only [F,J]; rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr u))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ l) (by positivity)
  refine ⟨η,hη.1,hη.2.le,?_⟩
  intro x hx
  have xp := edge.trans_le hx
  let G := fun y : ℝ => K*x*(F (x-y)+F (x+y))
  have gi : Integrable G := ((fi.comp_sub_left x).add (fi.comp_add_left x)).const_mul (K*x)
  have gp : 0≤ᵐ[volume] G := by
    filter_upwards [away x] with y n
    have dif (t : ℝ) (ht : t≠0) : 0≤F t := mul_nonneg (by positivity) (sub_nonneg.mpr (smooth_loss_order qp ht).2)
    exact mul_nonneg (mul_nonneg kp.le xp.le) (add_nonneg (dif _ n.1) (dif _ n.2))
  have p1 := singular_band_integrable hx
  have pq := smooth_band_integrable hx qp
  have M := integral_mono_ae (p1.sub pq) (gi.integrableOn (s:=Ioi spinEdge)) (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi spinEdge) measurableSet_Ioi, ae_restrict_of_ae (away x)] with y hy n
    have ratio : 1≤x/spinEdge := (one_le_div edge).mpr hx
    have one {t : ℝ} (ht : t≠0) (yt : y≤x+|t|) : density y*J t≤K*x*F t := by
      have b : |t|≤(x/spinEdge)*|t| := le_mul_of_one_le_left (abs_nonneg _) ratio
      have c : density y≤K*x*(1+|t|) := by
        have di := (density_bounds (le_of_lt hy)).2
        have xx := div_nonneg xp.le edge.le
        dsimp only [K]; nlinarith only [di,yt,b,xx,mul_nonneg xp.le (abs_nonneg t),show 1/spinEdge*x=x/spinEdge by ring,show 1/spinEdge*x*|t|=x/spinEdge*|t| by ring]
      exact (mul_le_mul_of_nonneg_right c (sub_nonneg.mpr (smooth_loss_order qp ht).2)).trans_eq (by dsimp [F]; ring)
    have a := one n.1 (by linarith only [neg_le_abs (x-y)] : y≤x+|x-y|)
    have b := one n.2 (by linarith only [le_abs_self (x+y),xp] : y≤x+|x+y|)
    change density y*kernel 1 x y-density y*kernel q x y≤G y
    dsimp only [kernel,G,J] at a b ⊢; linarith only [a,b,show K*x*(F (x-y)+F (x+y))=K*x*F (x-y)+K*x*F (x+y) by ring])
  have R := M.trans (setIntegral_le_integral gi gp)
  change (∫ y in Ioi spinEdge,density y*kernel 1 x y-density y*kernel q x y)≤∫ y : ℝ,K*x*(F (x-y)+F (x+y)) at R
  rw [integral_sub p1 pq,singular_band_mass hx,integral_const_mul,integral_add (fi.comp_sub_left x) (fi.comp_add_left x),
    integral_sub_left_eq_self,integral_add_left_eq_self] at R
  change (∫ t : ℝ,F t)<ε/(2*K) at H
  have T := mul_le_mul_of_nonneg_right ((lt_div_iff₀ (show 0<2*K by positivity)).mp H).le xp.le
  change (2*π/3-ε)*x≤∫ y in Ioi spinEdge,density y*kernel q x y
  linarith only [R,T,show K*x*((∫ t,F t)+∫ t,F t)=(∫ t,F t)*(2*K)*x by ring]

end ModularTwelve.Cut
