module
public import Spriet.NoWindowIncidence
public import Spriet.AllGroupsKD
public import Spriet.CompactOpenRealSpan
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Submodule
open scoped Classical ComplexConjugate
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

theorem sprietKD_rankOne (u v : Lp ℂ 2 m) :
    sprietKD m b (kernelToHS b (rankKernel u v)) =ᵐ[m.prod (sprietDualHaar m)]
      fun z => conj (z.2 z.1 : ℂ) * (u z.1 * conj (fourierPlancherel m v z.2)) := by
  let n := sprietDualHaar m
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let F := fourierPlancherel m
  change phaseUnitary (m.prod n) _ kdPhase_measurable
    (partialKernelUnitary b F ((kernelIsometry b).symm (kernelIsometry b (rankKernel u v)))) =ᵐ[m.prod n] _
  rw [LinearIsometryEquiv.symm_apply_apply, partialKernelUnitary_rankKernel]
  filter_upwards [phaseUnitary_ae (m.prod n) _ kdPhase_measurable (rankKernel u (F v)),
    rankKernel_ae u (F v)] with z hp hr
  rw [hp,hr,Circle.coe_inv_eq_conj]

variable (U : Subgroup G) (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G))
/-- The KD symbol of each normalized packet projector is the indicator of its translated
position and frequency rectangle, for product Haar almost every point. -/
theorem sprietKD_packet_symbol (a : G) (η : G →ₜ* Circle) :
    let v := windowHaarPacket m U hc ho a η
    sprietKD m b (kernelToHS b (rankKernel v v)) =ᵐ[m.prod (sprietDualHaar m)]
      fun z => if a⁻¹*z.1 ∈ U ∧ η*z.2⁻¹ ∈ dualWindow U then (1 : ℂ) else 0 := by
  intro v
  let n := sprietDualHaar m
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let M := m.real U
  let t : ℝ := (Real.sqrt M)⁻¹
  let F := fourierPlancherel m
  have hF : F v =ᵐ[n] fun χ => (t : ℂ) * (if η*χ⁻¹ ∈ dualWindow U then
        (η a : ℂ) * conj (χ a : ℂ) * (M : ℂ) else 0) := by
    have hv := windowHaarPacket_ae m U hc ho a η
    have hi : Integrable (fun x => v x) m := ((packet_integrable m U hc ho a η).const_mul (t : ℂ)).congr hv.symm
    filter_upwards [fourierPlancherel_integral m v hi] with χ hχ
    change fourierPlancherel m v χ = _
    rw [hχ]
    change (∫ x, v x * conj (χ x : ℂ) ∂m) = _
    rw [← packet_fourier_integral m U ho.measurableSet,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    change v x = (t : ℂ) * (if a⁻¹*x ∈ U then (η x : ℂ) else 0) at hx
    rw [hx,mul_assoc]
  have hM : 0 < M := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m U hc ho).symm
  have ht : (t : ℂ) ^ 2 * (M : ℂ) = 1 := by
    exact_mod_cast (show t^2*M = 1 by rw [show t^2 = M⁻¹ by rw [show t = _ from rfl, inv_pow,Real.sq_sqrt hM.le]]; exact inv_mul_cancel₀ hM.ne')
  filter_upwards [sprietKD_rankOne m b v v,
    (Measure.quasiMeasurePreserving_fst (μ := m) (ν := n)).ae (windowHaarPacket_ae m U hc ho a η),
    (Measure.quasiMeasurePreserving_snd (μ := m) (ν := n)).ae hF] with z hD hx hχ
  change v z.1 = _ at hx
  change F v z.2 = _ at hχ
  change _ = _ at hD
  rw [hD]
  change conj (z.2 z.1 : ℂ) * (v z.1 * conj (F v z.2)) = _
  rw [hx,hχ]
  by_cases hu : a⁻¹*z.1 ∈ U
  · by_cases hd : η*z.2⁻¹ ∈ dualWindow U
    · have he : η (a⁻¹*z.1) = z.2 (a⁻¹*z.1) := mul_inv_eq_one.mp (hd _ hu)
      have hz : η z.1 = η a * z.2 (a⁻¹*z.1) := by rw [← he, ← map_mul, mul_inv_cancel_left]
      have hphase : conj (z.2 z.1 : ℂ) * (η z.1 : ℂ) * conj (η a : ℂ) * (z.2 a : ℂ) = 1 := by
        rw [← Circle.coe_inv_eq_conj,← Circle.coe_inv_eq_conj,← Circle.coe_mul,← Circle.coe_mul,← Circle.coe_mul]
        rw [hz,map_mul,map_inv]
        change (((z.2 z.1)⁻¹ * (η a * ((z.2 a)⁻¹ * z.2 z.1)) * (η a)⁻¹ * z.2 a : Circle) : ℂ) = 1
        exact congrArg (fun q : Circle => (q : ℂ)) (show (z.2 z.1)⁻¹ * (η a * ((z.2 a)⁻¹ * z.2 z.1)) * (η a)⁻¹ * z.2 a = 1 by
          calc
            _ = ((z.2 z.1)⁻¹ * z.2 z.1) * ((η a)⁻¹ * η a) * ((z.2 a)⁻¹ * z.2 a) := by ac_rfl
            _ = 1 := by simp)
      simp only [rawPacket, hu, hd, ite_true, and_self, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      change _ = (1 : ℂ)
      calc
        _ = ((t : ℂ)^2 * (M : ℂ)) * (conj (z.2 z.1 : ℂ) * (η z.1 : ℂ) * conj (η a : ℂ) * (z.2 a : ℂ)) := by
          change conj (z.2 z.1 : ℂ) * ((t * (η z.1 : ℂ)) * ((t : ℂ) * (conj (η a : ℂ) * (z.2 a : ℂ) * (M : ℂ)))) = _
          ring
        _ = 1 := by rw [ht,hphase,mul_one]
    · simp [rawPacket,hd,hu]
  · simp [rawPacket,hu]
end Spriet
