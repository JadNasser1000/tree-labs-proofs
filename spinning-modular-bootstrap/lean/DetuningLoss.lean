import GreenIdentity
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

namespace ModularTwelve
open Real Set Filter MeasureTheory
open scoped Topology

/-- The parameter q is the cosine of the imaginary detuning angle. -/
noncomputable def smoothLoss (q t : ℝ) := -log ((cosh (π*t)-q)/(cosh (π*t)+q))

theorem smooth_loss_at_one (t : ℝ) : smoothLoss 1 t = -log (limitingSitePair t) := by
  by_cases ht : t=0
  · simp [ht,smoothLoss,limitingSitePair]
  have R := translated_zero_profile ht
  have eq := profile_log_pair (abs_pos.mpr ht)
  calc
    smoothLoss 1 t=bandProfile |t| := by simpa [translatedFactor,smoothLoss] using R
    _= -log (limitingSitePair t) := by simpa [limitingSitePair] using eq

theorem smooth_loss_order {q t : ℝ} (hq : q∈Ico 0 1) (ht : t≠0) :
    0≤smoothLoss q t ∧ smoothLoss q t≤smoothLoss 1 t := by
  let A := cosh (π*t)
  have ao : 1<A := one_lt_cosh.mpr (mul_ne_zero pi_ne_zero ht)
  have ap : 0<A := cosh_pos _
  have p : 0<A-q := sub_pos.mpr (hq.2.le.trans_lt ao)
  have b : 0<A+q := add_pos_of_pos_of_nonneg ap hq.1
  have one : 0<A-1 := sub_pos.mpr ao
  have ratio : (A-1)/(A+1)≤(A-q)/(A+q) := by
    rw [div_le_div_iff₀ (by positivity) b]
    nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr hq.2.le)]
  change 0≤ -log ((A-q)/(A+q)) ∧ -log ((A-q)/(A+q))≤ -log ((A-1)/(A+1))
  exact ⟨neg_nonneg.mpr (log_nonpos (div_pos p b).le ((div_le_one b).mpr (by linarith only [hq.1]))),
    neg_le_neg (log_le_log (div_pos one (by positivity)) ratio)⟩

theorem singular_loss_nonneg (t : ℝ) : 0≤smoothLoss 1 t := by
  by_cases z : t=0
  · simp [z,smoothLoss]
  · exact (smooth_loss_order (q:=0) ⟨le_rfl,zero_lt_one⟩ z).1.trans (smooth_loss_order ⟨le_rfl,zero_lt_one⟩ z).2

/-- The weighted singular kernel is integrable on the real line. The first
moment controls quantitative errors uniformly over all observation energies. -/
theorem weighted_singular_integrable : Integrable (fun t : ℝ => (1+|t|)*smoothLoss 1 t) := by
  have L : Integrable (smoothLoss 1) := by
    have val : (∫ t : ℝ,smoothLoss 1 t)=π := by simp_rw [smooth_loss_at_one]; exact limiting_pair_log_mass
    by_contra h; rw [integral_undef h] at val; exact pi_pos.ne val
  have bound : Integrable (fun t : ℝ => 108/(1+|t|)^2) := by
    have H := (integrable_one_add_norm (μ:=volume) (E:=ℝ) (r:=2) (by norm_num)).const_mul (108:ℝ)
    apply H.congr (ae_of_all _ (fun t => ?_))
    change 108*(1+‖t‖)^(-(2:ℝ))=_
    rw [Real.norm_eq_abs,rpow_neg (by positivity),rpow_two,div_eq_mul_inv]
  have J : Integrable (fun t : ℝ => |t| *smoothLoss 1 t) := by
    apply bound.mono' (Measurable.aestronglyMeasurable (by unfold smoothLoss; fun_prop))
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (singular_loss_nonneg _))]
    by_cases z : t=0
    · subst t; simp
    · have H := profile_tail (abs_pos.mpr z)
      have eq : smoothLoss 1 t=bandProfile |t| := by
        simpa [smoothLoss,translatedFactor] using translated_zero_profile z
      rw [eq]
      apply (mul_le_mul_of_nonneg_left H (abs_nonneg t)).trans_eq
      have pn := (abs_pos.mpr z).ne'; field_simp
  exact (L.add J).congr (ae_of_all _ (fun t => by change smoothLoss 1 t+|t| *smoothLoss 1 t=(1+|t|)*smoothLoss 1 t; ring))

/-- The loss in continuum potential under a fixed detuning can be made
arbitrarily small even in the first absolute moment. -/
theorem detuning_weighted_error :
    Tendsto (fun q : ℝ => ∫ t : ℝ,(1+|t|)*(smoothLoss 1 t-smoothLoss q t)) (𝓝[<] 1) (𝓝 0) := by
  have atom : ∀ᵐ t : ℝ ∂volume,t∉({0}:Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton _)
  have window : Ioo (0:ℝ) 1∈𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have T := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=𝓝[<] (1:ℝ))
    (F:=fun q t : ℝ => (1+|t|)*(smoothLoss 1 t-smoothLoss q t)) (f:=fun _ => (0:ℝ))
    (fun t : ℝ => (1+|t|)*smoothLoss 1 t) (Eventually.of_forall (fun _ => by unfold smoothLoss; fun_prop)) ?_
    weighted_singular_integrable ?_
  · simpa using T
  · filter_upwards [window] with q hq
    filter_upwards [atom] with t h
    obtain ⟨a,b⟩ := smooth_loss_order ⟨hq.1.le,hq.2⟩ (show t≠0 from h)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr b))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ a) (by positivity)
  · filter_upwards [atom] with t ht
    have ao := one_lt_cosh.mpr (mul_ne_zero pi_ne_zero (show t≠0 from ht))
    have apos : 0<cosh (π*t)+1 := by positivity
    have c : ContinuousAt (fun q : ℝ => smoothLoss q t) 1 :=
      (((continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
        (by change cosh (π*t)+1≠0; positivity)).log (div_pos (sub_pos.mpr ao) apos).ne').neg
    simpa using (((tendsto_const_nhds (x:=smoothLoss 1 t)).sub c.tendsto).const_mul (1+|t|)).mono_left (nhdsWithin_le_nhds (s:=Iio 1))

end ModularTwelve
