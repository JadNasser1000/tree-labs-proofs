import GreenArea
import GreenDensity
import EdgeOnset

namespace ModularTwelve
open Real Set MeasureTheory Filter
open scoped Topology

private theorem edge_value : sinh (π*spinEdge)=1 := by
  rw [spinEdge,mul_div_assoc']; exact critical_slit_value.2

private theorem abel_nonneg {q : ℝ} (qp : 0<q) (t : ℝ) : 0≤abelLoss q t := by
  unfold abelLoss
  by_cases z : cosh t=q
  · rw [z,sub_self,abs_zero,log_zero,sub_zero]
    apply log_nonneg; linarith only [one_le_cosh t,z,qp]
  · apply sub_nonneg.mpr (log_le_log (abs_pos.mpr (sub_ne_zero.mpr z)) _)
    rw [abs_le]; constructor <;> linarith only [cosh_pos t,qp]

/-- The continuum Riesz integral on the entire physical band, expressed in the
physical site coordinate and with its original counting density. -/
theorem physical_abel_potential {x : ℝ} (xe : spinEdge≤x) :
    (∫ y in Ioi spinEdge,arcosh (sinh (π*y))*abelLoss (cosh (π*x)) (π*y))=π^2*x/2 := by
  let X := cosh (π*x)
  let P := Ioi (1:ℝ)
  let D := Ioi spinEdge
  let K := fun y : ℝ => abelLoss X (π*y)
  let α := fun s : ℝ => arcsin (X/√(1+s^2))/s
  let f := fun (s y : ℝ) => if s<sinh (π*y) then layerWeight (sinh (π*y)) s*K y else 0
  have xp := (half_pos critical_slit_value.1).trans_le xe
  have Xp : 0<X := cosh_pos _
  have sp {y : ℝ} (hy : y∈D) : 1<sinh (π*y) := edge_value ▸ sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hy pi_pos)
  have ap {s : ℝ} (hs : s∈P) : 0<α s := div_pos (arcsin_pos.mpr (div_pos Xp (sqrt_pos.mpr (by positivity))))
    (one_pos.trans hs)
  have row {s : ℝ} (hs : s∈P) : (∫ y in D,f s y)=α s := by
    have eq := setIntegral_congr_fun (μ:=volume) (s:=D) measurableSet_Ioi (f:=f s)
      (g:=({y | s<sinh (π*y)}:Set ℝ).indicator (fun y => layerWeight (sinh (π*y)) s*K y))
      (fun y _ => by simp [f,Set.indicator_apply])
    rw [eq,setIntegral_indicator (measurableSet_lt measurable_const (by fun_prop))]
    change (∫ y in Ioi spinEdge ∩ {y | s<sinh (π*y)},layerWeight (sinh (π*y)) s*abelLoss (cosh (π*x)) (π*y))=_
    rw [physical_layer_abel xe hs]
    let q := X/√(1+s^2)
    have qpos : 0<q := div_pos Xp (sqrt_pos.mpr (by positivity))
    have V : (∫ t in Ioi (0:ℝ),abelLoss q t)=π*arcsin q := by
      rcases lt_or_ge q 1 with hl|hr
      · exact abel_unsaturated qpos hl
      · rw [abel_saturated hr,arcsin_of_one_le hr]; ring
    change 1/(π*s)*(∫ t in Ioi (0:ℝ),abelLoss q t)=arcsin q/s
    rw [V]; have spos := one_pos.trans (show 1<s from hs); field_simp
  have col {y : ℝ} (hy : y∈D) : (∫ s in P, f s y)=arcosh (sinh (π*y))*K y := by
    have eq := setIntegral_congr_fun (μ:=volume) (s:=P) measurableSet_Ioi (f:=fun s => f s y)
      (g:=(Iio (sinh (π*y))).indicator (fun s => layerWeight (sinh (π*y)) s*K y))
      (fun s _ => by simp only [f,Set.indicator_apply,mem_Iio])
    rw [eq,setIntegral_indicator measurableSet_Iio]
    change (∫ s in Ioo 1 (sinh (π*y)),layerWeight (sinh (π*y)) s*K y)=_
    rw [integral_mul_const,layer_weight_integral (sp hy)]
  have area : (∫ s in P, α s)=π^2*x/2 := band_arcsine_area xe
  have ai : IntegrableOn α P := by
    by_contra h; rw [integral_undef h] at area
    exact (show 0<π^2*x/2 by positivity).ne area
  have joint : Integrable (Function.uncurry f) ((volume.restrict P).prod (volume.restrict D)) := by
    have me : Measurable (Function.uncurry f) := by
      change Measurable (fun p : ℝ×ℝ => if p.1<sinh (π*p.2) then layerWeight (sinh (π*p.2)) p.1*K p.2 else 0)
      apply Measurable.ite (measurableSet_lt measurable_fst (by fun_prop)) _ measurable_const
      unfold layerWeight K abelLoss; fun_prop
    apply (integrable_prod_iff me.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=P) measurableSet_Ioi] with s hs
      by_contra h
      change ¬IntegrableOn (f s) D at h
      have W := row hs; rw [integral_undef h] at W; exact (ap hs).ne W
    · apply ai.congr
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=P) measurableSet_Ioi] with s hs
      rw [←row hs]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=D) measurableSet_Ioi] with y hy
      change f s y=‖f s y‖
      rw [Real.norm_eq_abs,abs_of_nonneg]; dsimp only [f]; split_ifs
      · exact mul_nonneg (div_nonneg (one_pos.trans (sp hy)).le
          (mul_nonneg (one_pos.trans hs).le (sqrt_nonneg _))) (abel_nonneg Xp _)
      · exact le_rfl
  have H := integral_integral_swap joint
  have b1 := setIntegral_congr_fun (μ:=volume) (s:=P) measurableSet_Ioi
      (f:=fun s => ∫ y in D, f s y) (g:=α) (fun _ hs => row hs)
  have b2 := setIntegral_congr_fun (μ:=volume) (s:=D) measurableSet_Ioi
      (f:=fun y => ∫ s in P, f s y) (g:=fun y => arcosh (sinh (π*y))*K y) (fun _ hy => col hy)
  rw [b1,b2,area] at H; exact H.symm

/-- Exact on-band value in the counting coordinate used by the actual site
product. No potential-theory identity is assumed. -/
theorem continuum_loss_on_band (x : ℝ) (xe : spinEdge≤x) :
    (∫ z in Ioi (0:ℝ),continuumLoss x z)=(2*π/3)*x := by
  let ρ := fun y : ℝ => (2/3:ℝ)*edgeInverse y
  have cc : Continuous ρ := (show Continuous edgeInverse from
    (continuousOn_arcosh.comp_continuous (f:=fun y : ℝ => max 1 (sinh (π*y))) (by fun_prop)
      (fun y => show 1≤max 1 (sinh (π*y)) from le_max_left _ _)).div_const π).const_mul _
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
  have cv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi deriv
    (strict.injOn.mono Ioi_subset_Ici_self) (continuumLoss x)
  rw [im] at cv
  rw [cv]
  let c := 4/(3*π)
  have eq : (∫ y in Ioi spinEdge,|ρ y| • continuumLoss x (spinCount y)) =
      ∫ y in Ioi spinEdge,c*(arcosh (sinh (π*y))*abelLoss (cosh (π*x)) (π*y)) := by
    apply integral_congr_ae
    change ∀ᵐ y : ℝ ∂volume.restrict (Ioi spinEdge), _=_
    rw [ae_restrict_iff' measurableSet_Ioi]
    have atom : ∀ᵐ y : ℝ ∂volume, y∉({x}:Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [atom] with y ne
    intro hy
    have ep : 0<spinEdge := half_pos critical_slit_value.1
    have inc := sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left (show spinEdge<y from hy) pi_pos)
    rw [edge_value] at inc
    have eqp : sitePair x y 0=((cosh (π*y)-cosh (π*x))/(cosh (π*y)+cosh (π*x)))^2 := by
      simp only [sitePair,mul_zero,cos_zero,sin_zero,mul_one,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
      rw [div_pow]; ring_nf
    have neq : cosh (π*y)-cosh (π*x)≠0 := by
      intro h; apply ne
      apply (mul_right_inj' pi_ne_zero).mp
      exact cosh_strictMonoOn.injOn (mul_nonneg pi_pos.le (ep.trans hy).le)
        (mul_nonneg pi_pos.le (ep.le.trans xe)) (sub_eq_zero.mp h)
    have rnon : 0≤ρ y := mul_nonneg (by norm_num) (div_nonneg (arcosh_nonneg (le_max_left _ _)) pi_pos.le)
    rw [abs_of_nonneg rnon,smul_eq_mul,continuumLoss,inv y hy,eqp,log_pow,
      log_div neq (add_pos (cosh_pos _) (cosh_pos _)).ne']
    unfold abelLoss ρ edgeInverse c; rw [max_eq_right inc.le,log_abs]; push_cast; ring
  rw [eq,integral_const_mul,physical_abel_potential xe]
  dsimp [c]; field_simp; ring

/-- Unconditional strict positivity of the original negative Fourier projection
through any prescribed finite number of onset cells. -/
theorem projected_positive_fixed_edge_cells (N : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ x : ℝ, spinSite d 0≤x → x≤spinSite d N →
      seedThreshold d≤d*x^2/3 → 0<projectedSeed d (d*x^2/3) :=
  fixed_cells_projected_positive continuum_loss_on_band N

end ModularTwelve
