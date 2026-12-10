import GreenAngular
import Mathlib.MeasureTheory.Integral.Prod

namespace ModularTwelve
open Real Set MeasureTheory Filter
open scoped Topology

/-- Second layer-cake integral in the on-band strip potential. -/
theorem band_arcsine_area {x : ℝ} (xe : spinEdge≤x) :
    (∫ s in Ioi (1:ℝ), arcsin (cosh (π*x)/√(1+s^2))/s)=π^2*x/2 := by
  let X := cosh (π*x)
  let D := Ioo (0:ℝ) (π/2)
  let P := Ioi (1:ℝ)
  let S := fun θ : ℝ => √((X^2-sin θ^2)/sin θ^2)
  let α := fun s : ℝ => arcsin (X/√(1+s^2))
  let f := fun (θ s : ℝ) => if sin θ < X/√(1+s^2) then s⁻¹ else 0
  have ep : 0<spinEdge := half_pos critical_slit_value.1
  have xp := ep.trans_le xe
  have Xp : 0<X := cosh_pos _
  have X2 : 2≤X^2 := by
    have atE : sinh (π*spinEdge)=1 := by rw [spinEdge,mul_div_assoc']; exact critical_slit_value.2
    have L := sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left xe pi_pos.le)
    rw [atE] at L
    have V := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) L 2
    dsimp only [X]; linarith only [V,cosh_sq_sub_sinh_sq (π*x)]
  have pp := pi_div_two_pos
  have aPos (s : ℝ) : 0<α s := arcsin_pos.mpr (div_pos Xp (sqrt_pos.mpr (by positivity)))
  have sinp {θ : ℝ} (ht : θ∈D) : 0<sin θ := sin_pos_of_pos_of_lt_pi ht.1 (by linarith only [ht.2,pi_pos])
  have sin1 {θ : ℝ} (ht : θ∈D) : sin θ<1 := by
    rw [←sin_pi_div_two]
    exact strictMonoOn_sin ⟨by linarith only [ht.1,pp],ht.2.le⟩ ⟨by linarith only [pp],le_rfl⟩ ht.2
  have range {θ : ℝ} (ht : θ∈D) : 1<S θ := by
    have sp := sinp ht
    have bound := (sq_lt_sq₀ sp.le (by norm_num : (0:ℝ)≤1)).mpr (sin1 ht)
    apply (lt_sqrt (by norm_num : (0:ℝ)≤1)).mpr
    apply (lt_div_iff₀ (sq_pos_of_pos sp)).mpr; nlinarith only [X2,bound]
  have cut {θ s : ℝ} (ht : θ∈D) (hs : s∈P) : sin θ < X/√(1+s^2) ↔ s<S θ := by
    have sp := sinp ht
    have p : 0<s := one_pos.trans (show 1<s from hs)
    have r : 0<√(1+s^2) := sqrt_pos.mpr (by positivity)
    rw [lt_div_iff₀ r,←sq_lt_sq₀ (mul_pos sp r).le Xp.le,mul_pow,sq_sqrt (by positivity)]
    unfold S; rw [lt_sqrt p.le,lt_div_iff₀ (sq_pos_of_pos sp)]
    constructor <;> intro h <;> nlinarith only [h]
  have row {θ : ℝ} (ht : θ∈D) :
      (∫ s in P,f θ s)=log (S θ) := by
    have R := range ht
    have eq := setIntegral_congr_fun (μ:=volume) (s:=P) measurableSet_Ioi
      (f:=f θ) (g:=(Iio (S θ)).indicator (fun s : ℝ => s⁻¹)) (fun s hs => by
        simp only [f,Set.indicator_apply,mem_Iio,cut ht hs])
    rw [eq,setIntegral_indicator measurableSet_Iio]
    change (∫ s in Ioo (1:ℝ) (S θ),s⁻¹)=_
    rw [setIntegral_congr_set (μ:=volume) Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le R.le,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans R),div_one]
  have col (s : ℝ) : (∫ θ in D,f θ s)=(α s)/s := by
    have eq := setIntegral_congr_fun (μ:=volume) (s:=D) measurableSet_Ioo
      (f:=fun θ => f θ s) (g:=(Iio (α s)).indicator (fun _ : ℝ => s⁻¹)) (fun θ ht => by
        have H := lt_arcsin_iff_sin_lt' (x:=θ) (y:=X/√(1+s^2)) ⟨by linarith only [ht.1,pp],ht.2⟩
        simp only [f,Set.indicator_apply,mem_Iio,α,H])
    rw [eq,setIntegral_indicator measurableSet_Iio]
    have inter : D ∩ Iio (α s)=Ioo 0 (α s) := by
      ext t; constructor
      · intro h; exact ⟨h.1.1,h.2⟩
      · intro h; exact ⟨⟨h.1,h.2.trans_le (arcsin_le_pi_div_two _)⟩,h.2⟩
    rw [inter,setIntegral_const,Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (aPos s).le,smul_eq_mul,div_eq_mul_inv]
  have eval : (∫ θ in D,log (S θ))=π^2*x/2 := by
    have eq := setIntegral_congr_fun (μ:=volume) (s:=D) measurableSet_Ioo
      (f:=fun θ => log (S θ)) (g:=fun θ => (1/2:ℝ)*log (X^2-sin θ^2)-log (sin θ)) (fun θ ht => by
        have sp := sinp ht
        have ub := (sq_lt_sq₀ sp.le (by norm_num : (0:ℝ)≤1)).mpr (sin1 ht)
        have yp : 0<X^2-sin θ^2 := by nlinarith only [ub,X2]
        dsimp only [S]; rw [log_sqrt (div_pos yp (sq_pos_of_pos sp)).le,
          log_div yp.ne' (sq_pos_of_pos sp).ne',log_pow]; push_cast; ring)
    rw [eq]
    change (∫ θ in Ioo (0:ℝ) (π/2),_)=_
    rw [setIntegral_congr_set (μ:=volume) Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le pp.le]
    exact band_angular_log_integral xp
  have logInt : IntegrableOn (fun θ => log (S θ)) D := by
    by_contra h; rw [integral_undef h] at eval
    exact (show 0<π^2*x/2 by positivity).ne eval
  have joint : Integrable (Function.uncurry f) ((volume.restrict D).prod (volume.restrict P)) := by
    have me : Measurable (Function.uncurry f) := by
      change Measurable (fun p : ℝ×ℝ => if sin p.1<X/√(1+p.2^2) then p.2⁻¹ else 0)
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
    apply (integrable_prod_iff me.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=D) measurableSet_Ioo] with θ ht
      by_contra h
      have H := row ht
      change ¬IntegrableOn (f θ) P at h
      rw [integral_undef h] at H
      exact (log_pos (range ht)).ne H
    · apply logInt.congr
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=D) measurableSet_Ioo] with θ ht
      rw [←row ht]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=P) measurableSet_Ioi] with s hs
      have sp : 0<s := one_pos.trans (show 1<s from hs)
      change f θ s=‖f θ s‖
      rw [Real.norm_eq_abs,abs_of_nonneg]; dsimp only [f]; split_ifs <;> positivity
  have swap := integral_integral_swap joint
  have R := setIntegral_congr_fun (μ:=volume) (s:=D) measurableSet_Ioo
      (f:=fun θ => ∫ s in P,f θ s) (g:=fun θ => log (S θ)) (fun _ ht => row ht)
  rw [R,eval] at swap
  simp_rw [col] at swap
  exact swap.symm

end ModularTwelve
