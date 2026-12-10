module
public import Compact12.Compact
public import Compact12.NuclearHS
public import Spriet.Equation11
@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Classical Topology ComplexConjugate ENNReal
namespace Spriet.Compact12
open Global
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (W : OpenWindows G)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

include b in
theorem paired_window_measure : sprietDualHaar m = windowDualMeasure m W.1 W.2.1 W.2.2 := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let n := sprietDualHaar m
  let p := windowDualMeasure m W.1 W.2.1 W.2.2
  let : p.IsHaarMeasure := windowDualMeasure_haar m W.1 W.2.1 W.2.2
  let v := windowHaarPacket m W.1 W.2.1 W.2.2 1 1
  let A := kernelIsometry b (rankKernel v v)
  let q := sprietKD m b A
  let R := (W.1 : Set G) ×ˢ (dualWindow W.1 : Set (G →ₜ* Circle))
  have hq : ‖q‖ = 1 := by
    rw [show ‖q‖ = ‖A‖ from (sprietKD m b).norm_map _,show ‖A‖ = _ from (kernelIsometry b).norm_map _,
      rankKernel_norm,show ‖v‖ = 1 from windowHaarPacket_unit m W.1 W.2.1 W.2.2 1 1,one_mul]
  have he : (fun z => ‖q z‖^2) =ᵐ[m.prod n] R.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [sprietKD_packet_symbol m b W.1 W.2.1 W.2.2 1 1] with z hz
    change q z = _ at hz
    simp only [inv_one,one_mul] at hz
    by_cases hz' : z.1 ∈ W.1 ∧ z.2 ∈ dualWindow W.1
    · have h : z ∈ R := hz'
      simp [hz,hz',Set.indicator_of_mem h]
    · have h : z ∉ R := hz'
      simp [hz,hz',Set.indicator_of_notMem h]
  have hr := l2_norm_sq_integral q
  rw [hq,one_pow,integral_congr_ae he,integral_indicator (W.2.2.measurableSet.prod
    (dualWindow_isOpen W.1 W.2.1).measurableSet),setIntegral_const] at hr
  have hmass : m.real W.1 * n.real (dualWindow W.1) = 1 := by
    simpa only [R,measureReal_prod_prod,smul_eq_mul,mul_one] using hr.symm
  have hreal : n.real (dualWindow W.1) = p.real (dualWindow W.1) :=
    mul_left_cancel₀ (compact_open_volume_ne_zero m W.1 W.2.1 W.2.2)
      (hmass.trans (nested_window_mass m W.1 W.1 le_rfl W.2.1 W.2.2 W.2.1 W.2.2).symm)
  have hmass' : n (dualWindow W.1) = p (dualWindow W.1) := by
    simpa only [measureReal_def,ENNReal.ofReal_toReal (dualWindow_isCompact W.1 W.2.2).measure_lt_top.ne]
      using congrArg ENNReal.ofReal hreal
  let K := dualPositiveWindow W.1 W.2.1 W.2.2
  exact (Measure.haarMeasure_unique n K).trans ((congrArg (fun t : ℝ≥0∞ => t • Measure.haarMeasure K) hmass').trans
    (Measure.haarMeasure_unique p K).symm)

def sourceKDPositive (A : HSOperators m b) := ∀ᵐ z ∂m.prod (sprietDualHaar m),
  0 ≤ (sprietKD m b A z).re ∧ (sprietKD m b A z).im = 0

theorem source_window_positive (A : HSOperators m b) :
    sourceKDPositive m b A ↔ kdPositive m W.1 W.2.1 W.2.2 (compactOpen_separation m W) b A := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : (windowDualMeasure m W.1 W.2.1 W.2.2).IsHaarMeasure := windowDualMeasure_haar m W.1 W.2.1 W.2.2
  let P := packetLp m W.1 W.2.1 W.2.2
  have hi (c : PacketCoeffs G) : Integrable (fun x => P c x) m := by
    apply (finite_packet_inversion m W.1 W.2.1 W.2.2 c.support c Prod.fst Prod.snd).1.congr
    simpa only [← packetExpansion_sum] using (packetLp_ae m W.1 W.2.1 W.2.2 c).symm
  let test (ν : Measure (G →ₜ* Circle)) [SFinite ν] (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 ν) :=
    let D := fourierOperatorKD m b ν F A
    ∀ᵐ z ∂m.prod ν, 0 ≤ (D z).re ∧ (D z).im = 0
  have compare (ν τ : Measure (G →ₜ* Circle)) [SFinite ν] [SFinite τ]
      (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (H : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 τ)
      (eq : ν = τ) (f : ∀ c, F (P c) =ᵐ[ν] groupFourierIntegral m (P c))
      (g : ∀ c, H (P c) =ᵐ[τ] groupFourierIntegral m (P c)) : test ν F ↔ test τ H := by
    subst τ
    have he : (F : _ → _) = H := (packetLp_dense m W.1 W.2.1 W.2.2 (compactOpen_separation m W)).equalizer
      F.continuous H.continuous (funext fun c => Lp.ext ((f c).trans (g c).symm))
    rw [show F = H from LinearIsometryEquiv.ext (congrFun he)]
  exact compare _ _ (fourierPlancherel m) (compactOpenPlancherel m W) (paired_window_measure m W b)
    (fun c => fourierPlancherel_integral m _ (hi c)) (fun c => compactOpenPlancherel_integral m W _ (hi c))
end Spriet.Compact12
