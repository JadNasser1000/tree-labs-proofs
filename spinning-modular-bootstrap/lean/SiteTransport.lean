import DetuningLoss
import VariationMesh

namespace ModularTwelve.Cut
open Real Set Filter MeasureTheory
open scoped Topology

noncomputable def density (y : ℝ) := (2/3:ℝ)*edgeInverse y
noncomputable def kernel (q x y : ℝ) := smoothLoss q (x-y)+smoothLoss q (x+y)

private theorem edge_value : sinh (π*spinEdge)=1 := by
  rw [spinEdge,mul_div_assoc']; exact critical_slit_value.2

theorem inverse_continuous : Continuous edgeInverse := by
  exact (continuousOn_arcosh.comp_continuous (f:=fun x : ℝ => max 1 (sinh (π*x)))
    (by fun_prop) (fun x => show 1≤max 1 (sinh (π*x)) from le_max_left _ _)).div_const π

theorem inverse_bounds {x : ℝ} (hx : spinEdge≤x) :
    x-spinEdge≤edgeInverse x ∧ edgeInverse x≤x := by
  have e0 : 0<spinEdge := half_pos critical_slit_value.1
  have one : 1≤sinh (π*x) := edge_value ▸ sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hx pi_pos.le)
  have h := Real.arcosh_nonneg one
  have pos : 0≤π*x := mul_nonneg pi_pos.le (e0.le.trans hx)
  have dif : 0≤π*(x-spinEdge) := mul_nonneg pi_pos.le (sub_nonneg.mpr hx)
  have H : cosh (π*(x-spinEdge))≤sinh (π*x) := by
    rw [show π*x=π*spinEdge+π*(x-spinEdge) by ring,sinh_add,edge_value,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (cosh_pos _).le (sinh_nonneg_iff.mpr dif))
  have U : sinh (π*x)≤cosh (π*x) := by
    have k := exp_pos (-(π*x))
    rw [sinh_eq,cosh_eq]; linarith
  simp only [edgeInverse,max_eq_right one]
  constructor
  · apply (le_div_iff₀ pi_pos).2
    rw [mul_comm]
    exact (cosh_strictMonoOn.le_iff_le dif h).1 (by rwa [cosh_arcosh one])
  · apply (div_le_iff₀ pi_pos).2
    rw [mul_comm x π]
    exact (cosh_strictMonoOn.le_iff_le h pos).1 (by rwa [cosh_arcosh one])


theorem density_continuous : Continuous density := inverse_continuous.const_mul _

theorem density_bounds {y : ℝ} (hy : spinEdge≤y) : 0≤density y ∧ density y≤(2/3)*y := by
  have b := inverse_bounds hy
  exact ⟨mul_nonneg (by norm_num) ((sub_nonneg.mpr hy).trans b.1),mul_le_mul_of_nonneg_left b.2 (by norm_num)⟩

theorem density_positive {y : ℝ} (hy : spinEdge<y) : 0<density y :=
  mul_pos (by norm_num) ((sub_pos.mpr hy).trans_le (inverse_bounds hy.le).1)

theorem count_transport (g : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ),g (continuousSite t))=∫ y in Ioi spinEdge,density y*g y := by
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
    (strict.injOn.mono Ioi_subset_Ici_self) (fun t => g (continuousSite t))
  rw [im] at cv
  rw [cv]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have nn : 0≤ρ y := mul_nonneg (by norm_num) (div_nonneg (arcosh_nonneg (le_max_left _ _)) pi_pos.le)
  change |ρ y| • g (continuousSite (spinCount y))=ρ y *g y
  rw [abs_of_nonneg nn,smul_eq_mul,inv y hy]

theorem singular_band_mass {x : ℝ} (hx : spinEdge≤x) :
    (∫ y in Ioi spinEdge,density y*kernel 1 x y)=(2*π/3)*x := by
  rw [←count_transport,←continuum_loss_on_band x hx]
  apply integral_congr_ae
  change ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), _=_
  rw [ae_restrict_iff' measurableSet_Ioi]
  have atom : ∀ᵐ t : ℝ ∂volume,t∉({spinCount x}:Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [atom] with t nt
  intro ht
  let y := continuousSite t
  have yf := continuous_site_spec (show 0<t from ht)
  have yx : y≠x := fun eq => nt (show t=spinCount x from yf.2.symm.trans (congrArg spinCount eq))
  have ep := half_pos critical_slit_value.1
  have xp := ep.trans_le hx
  have yp := ep.trans yf.1
  have plus : 0<x+y := add_pos xp yp
  have den (u : ℝ) (un : u≠0) : translatedFactor u 0≠0 := by
    unfold translatedFactor; rw [mul_zero,cos_zero]; exact div_ne_zero
      (sub_pos.mpr (one_lt_cosh.mpr (mul_ne_zero pi_ne_zero un))).ne' (add_pos (cosh_pos _) one_pos).ne'
  change smoothLoss 1 (x-y)+smoothLoss 1 (x+y)= -log (sitePair x y 0)
  rw [site_pair_factorization,log_mul (den _ (sub_ne_zero.mpr yx.symm)) (den _ plus.ne')]
  simp only [translatedFactor,smoothLoss,mul_zero,cos_zero]; ring

theorem singular_band_integrable {x : ℝ} (hx : spinEdge≤x) :
    IntegrableOn (fun y => density y*kernel 1 x y) (Ioi spinEdge) := by
  have H := singular_band_mass hx
  by_contra h
  rw [integral_undef h] at H
  have xp := (half_pos critical_slit_value.1).trans_le hx
  exact (show 0<(2*π/3)*x by positivity).ne H

end ModularTwelve.Cut
