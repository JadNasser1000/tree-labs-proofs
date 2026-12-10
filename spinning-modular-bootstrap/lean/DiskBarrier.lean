import DiskGeometry
import DiskSelection

namespace ModularTwelve
open Real MeasureTheory Set Filter
open scoped ENNReal

noncomputable def vacuumChiral (α t : ℝ) :=
  chiral (4*π*α) ((4*π*α)*(1-√(1-1/α))) t
noncomputable def diagonalSlice (F : ℂ × ℂ → ℂ) (δ : ℝ) (z : ℂ) :=
  F (z+(δ:ℂ),z-(δ:ℂ))
noncomputable def physicalCardyDensity (α : ℝ) (F : ℂ × ℂ → ℂ) (p : ℝ × ℝ) :=
  ENNReal.ofReal (‖F ((p.1:ℂ),(p.2:ℂ))‖ * (vacuumChiral α p.1 * vacuumChiral α p.2))

theorem physical_chiral_nonneg {α : ℝ} (hα : 2≤α) (t : ℝ) :
    0≤vacuumChiral α t := by
  let A := 4*π*α
  let k := A*(1-√(1-1/α))
  obtain ⟨hk,hkA⟩ := cardy_gap_parameter hα
  have hk0 : 0≤k := zero_le_one.trans hk
  have hA : 0≤A := hk0.trans hkA
  change 0 ≤ cosh (A*t) - cosh ((A-k)*t)
  apply sub_nonneg.2
  apply cosh_le_cosh.2
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hkA),abs_of_nonneg hA]
  exact mul_le_mul_of_nonneg_right (sub_le_self A hk0) (abs_nonneg _)

/-- The continuum disk obstruction with the actual two-dimensional Cardy masses and the
factored strip supremum as input. No selection, one-dimensional peak, tail, or potential
hypotheses are required. -/
theorem radius_from_quadrant_masses {α r J : ℝ} (F : ℂ × ℂ → ℂ) (hα : 2≤α)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit) (hJ : 0<J) (hlarge : exp 1≤4*π*α)
    (hcont : Continuous (fun p : ℝ × ℝ => F ((p.1:ℂ),(p.2:ℂ))))
    (hswap : ∀ x y : ℝ,F ((y:ℂ),(x:ℂ))=F ((x:ℂ),(y:ℂ)))
    (hg : ∀ δ ∈ Icc 0 (r/√2), AnalyticOnNhd ℂ (diagonalSlice F δ) unitStrip)
    (he : ∀ δ ∈ Icc 0 (r/√2), ∀ z ∈ unitStrip, diagonalSlice F δ (-z)=diagonalSlice F δ z)
    (hbound : ∀ δ ∈ Icc 0 (r/√2), ∀ z ∈ unitStrip, ‖diagonalSlice F δ z‖ ≤ 150*(4*π*α)*J)
    (hin : ENNReal.ofReal (J/3)<quadrantDiskMass r (physicalCardyDensity α F))
    (hout : quadrantOutsideMass r (physicalCardyDensity α F) ≤ ENNReal.ofReal (8*J)) :
    criticalSlit-r ≤ radiusCoefficient*(log (4*π*α)/(4*π*α))^(2/3:ℝ) := by
  let f := physicalCardyDensity α F
  let G := diagonalSlice F
  let D := Icc 0 (r/√2)
  let b := fun δ : ℝ => diskTip r δ
  let H := fun p : ℝ × ℝ => ‖F ((p.1:ℂ),(p.2:ℂ))‖ * (vacuumChiral α p.1*vacuumChiral α p.2)
  have ch : Continuous H := by
    apply hcont.norm.mul
    unfold vacuumChiral chiral
    fun_prop
  have fmeas : Measurable f := ENNReal.measurable_ofReal.comp ch.measurable
  have fs (p : ℝ × ℝ) : f p.swap=f p := by
    dsimp [f,physicalCardyDensity]
    rw [hswap,mul_comm (vacuumChiral α p.2)]
  have r0 : 0≤r := by linarith [critical_slit_value.1]
  have physical (δ x : ℝ) : ‖G δ (x:ℂ)‖ * cardyWeight α δ x=H (x+δ,x-δ) := by
    simp [G,diagonalSlice,cardyWeight,H,vacuumChiral]
  have nonneg (p : ℝ × ℝ) : 0≤H p := mul_nonneg (norm_nonneg _) (mul_nonneg (physical_chiral_nonneg hα _) (physical_chiral_nonneg hα _))
  have bc : Continuous b := by dsimp [b,diskTip]; fun_prop
  let inner := fun δ : ℝ => ∫⁻ x in Icc δ (b δ), f (x+δ,x-δ)
  have mInner : Measurable inner := by
    let U := {p : ℝ × ℝ | p.1≤p.2 ∧ p.2≤b p.1}
    have um : MeasurableSet U := (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (bc.measurable.comp measurable_fst))
    let V := fun p : ℝ × ℝ => f (p.2+p.1,p.2-p.1)
    have vm : Measurable V := fmeas.comp (by fun_prop)
    have h := (vm.indicator um).lintegral_prod_right' (ν:=volume)
    convert h using 1
    funext δ
    dsimp [inner]
    rw [←lintegral_indicator measurableSet_Icc]
    rfl
  have geom (δ : ℝ) (hδ : δ∈D) : δ≤b δ := by
    have h := (le_div_iff₀ (show (0:ℝ)<√2 by positivity)).1 hδ.2
    have hh := pow_le_pow_left₀ (mul_nonneg hδ.1 (Real.sqrt_nonneg _)) h 2
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hh
    exact Real.le_sqrt_of_sq_le (by nlinarith only [hh])
  have same (δ : ℝ) (hδ : δ∈D) : ENNReal.ofReal (insideLine α r G δ)=inner δ := by
    have c : Continuous (fun x : ℝ => H (x+δ,x-δ)) := ch.comp (by fun_prop)
    have i : IntegrableOn (fun x : ℝ => H (x+δ,x-δ)) (Icc δ (b δ)) := c.integrableOn_Icc
    unfold insideLine
    simp_rw [physical]
    rw [intervalIntegral.integral_of_le (geom δ hδ),←integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun x => nonneg _)]
    rfl
  have insidePos (δ : ℝ) (hδ : δ∈D) : 0 ≤ insideLine α r G δ :=
    intervalIntegral.integral_nonneg (geom δ hδ) (fun x _ => (physical δ x).trans_ge (nonneg _))
  have μint : (∫⁻ δ in D,inner δ) ≠ ⊤ := by
    have d0 : 0≤r/√2 := by positivity
    let S := Icc (-r-r,-r-r) (r+r,r+r)
    have comp : IsCompact S := isCompact_Icc
    obtain ⟨p,hp,hmax⟩ := comp.exists_isMaxOn (show S.Nonempty by exact ⟨(0,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩) ch.continuousOn
    have ub (δ : ℝ) (hδ : δ∈D) : inner δ ≤ ENNReal.ofReal (H p)*ENNReal.ofReal (2*r) := by
      have δr := hδ.2.trans (div_le_self r0 (Real.one_le_sqrt.mpr (by norm_num)))
      have br : b δ≤r := (Real.sqrt_le_iff).2 ⟨r0,sub_le_self _ (sq_nonneg _)⟩
      let M := Icc δ (b δ)
      have hi : (∫⁻ x in M,f (x+δ,x-δ)) ≤ ∫⁻ _ in M,ENNReal.ofReal (H p) := by
        apply lintegral_mono_ae
        apply ae_restrict_of_forall_mem measurableSet_Icc
        intro x hx
        have hx1 := hx.2.trans br
        have hx0 := hδ.1.trans hx.1
        apply ENNReal.ofReal_le_ofReal
        exact hmax (show (x+δ,x-δ)∈S by constructor <;> constructor <;> linarith [hδ.1])
      apply hi.trans
      rw [setLIntegral_const,Real.volume_Icc]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [hδ.1])) _
    apply ne_top_of_le_ne_top _ (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc ub))
    rw [setLIntegral_const,Real.volume_Icc]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have eqae : (fun δ => (inner δ).toReal) =ᵐ[volume.restrict D] insideLine α r G := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro δ hδ
    change (inner δ).toReal = _
    rw [←same δ hδ,ENNReal.toReal_ofReal (insidePos δ hδ)]
  have ii := (integrable_toReal_of_lintegral_ne_top mInner.aemeasurable μint).congr eqae
  have disk := disk_slice_mass r0 f fmeas fs
  have ext := disk_slice_exterior r0 f fmeas fs
  change quadrantDiskMass r f=4*(∫⁻ δ in D,inner δ) at disk
  have HI : ENNReal.ofReal (J/3) < 4*(∫⁻ δ in D,inner δ) := hin.trans_eq disk
  have HR := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) μint)).2 HI
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,←integral_toReal mInner.aemeasurable
    (ae_lt_top mInner μint),integral_congr_ae eqae] at HR
  norm_num only [ENNReal.toReal_ofNat] at HR
  have Eeq (δ : ℝ) : outsideLine α r G δ = ∫⁻ x in Ioi (b δ),f (x+δ,x-δ) := by
    unfold outsideLine
    simp_rw [physical]
    rfl
  have Emeas : Measurable (outsideLine α r G) := by
    let V := fun p : ℝ × ℝ => f (p.2+p.1,p.2-p.1)
    have vm : Measurable V := fmeas.comp (by fun_prop)
    have um := measurableSet_lt (bc.measurable.comp measurable_fst) measurable_snd
    have h := (vm.indicator um).lintegral_prod_right' (ν:=volume)
    convert h using 1
    funext δ
    rw [Eeq,←lintegral_indicator measurableSet_Ioi]
    rfl
  apply radius_from_disk_offsets G hα hr hr1 hJ hlarge hg he hbound ii Emeas (by linarith only [HR])
  have K := ext.trans hout
  change 4*(∫⁻ δ in D,∫⁻ x in Ioi (b δ),f (x+δ,x-δ)) ≤ _ at K
  simp_rw [←Eeq] at K
  change 4*(∫⁻ δ in D,outsideLine α r G δ)≤ENNReal.ofReal (8*J) at K
  have K' : (∫⁻ δ in D,outsideLine α r G δ) ≤ ENNReal.ofReal (2*J) := by
    apply (ENNReal.mul_le_mul_iff_right (a:=4) (by norm_num) (by norm_num)).1
    rw [show (4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    convert K using 1 <;> norm_num; ring
  exact K'.trans (ENNReal.ofReal_le_ofReal (by linarith))

end ModularTwelve
