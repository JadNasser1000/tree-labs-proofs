module
public import Spriet.FinitePacketSpan

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical ComplexConjugate
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A larger compact subgroup indicator is an explicit finite sum of smaller open cosets. -/
theorem finite_window_indicator (U V : Subgroup G) (h : U ≤ V) (ho : IsOpen (U : Set G))
    (hv : IsCompact (V : Set G)) :
    ∃ (s : Finset (G ⧸ U)) (a : (G ⧸ U) → G), packetSum U s (fun _ => 1) a (fun _ => 1) =
      fun x => if x ∈ V then (1 : ℂ) else 0 := by
  let π := QuotientGroup.mk' U
  let : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology ho
  have hs : (π '' (V : Set G)).Finite := (hv.image QuotientGroup.continuous_mk).finite_of_discrete
  let a (q : G ⧸ U) := (QuotientGroup.mk_surjective q).choose
  have ha (q : G ⧸ U) : π (a q) = q := (QuotientGroup.mk_surjective q).choose_spec
  have eq (q : G ⧸ U) (x : G) : (a q)⁻¹*x ∈ U ↔ q = π x := by
    calc
      _ ↔ π (a q) = π x := QuotientGroup.eq.symm
      _ ↔ q = π x := by rw [ha]
  have mem (x : G) : π x ∈ hs.toFinset ↔ x ∈ V := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    have hz : y⁻¹*x ∈ U := QuotientGroup.eq.mp hyx
    simpa using V.mul_mem hy (h hz)
  refine ⟨hs.toFinset, a, funext fun x => ?_⟩
  change (∑ q ∈ hs.toFinset, (1 : ℂ) * (if (a q)⁻¹*x ∈ U then (1 : ℂ) else 0)) = _
  simp [eq, mem x]

variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]

/-- Inversion of a finite union of small cosets gives reciprocal mass at every larger window. -/
theorem nested_window_mass (U V : Subgroup G) (h : U ≤ V) (hc : IsCompact (U : Set G))
    (ho : IsOpen (U : Set G)) (hv : IsCompact (V : Set G)) (hvo : IsOpen (V : Set G)) :
    m.real V * (windowDualMeasure m U hc ho).real (dualWindow V) = 1 := by
  obtain ⟨s, a, he⟩ := finite_window_indicator U V h ho hv
  let n := windowDualMeasure m U hc ho
  let f := fun x : G => if x ∈ V then (1 : ℂ) else 0
  have hι := (finite_packet_inversion m U hc ho s (fun _ => 1) a (fun _ => 1)).2.2 1
  rw [he] at hι
  have hF (χ : G →ₜ* Circle) : groupFourierIntegral m f χ =
      (dualWindow V : Set (G →ₜ* Circle)).indicator (fun _ => (m.real V : ℂ)) χ := by
    have ht := packet_fourier_integral m V hvo.measurableSet 1 (1 : G →ₜ* Circle) χ
    simpa [groupFourierIntegral, f, Set.indicator, Subgroup.inv_mem_iff] using ht
  change (∫ χ : G →ₜ* Circle, groupFourierIntegral m f χ * (χ 1 : ℂ) ∂n) = f 1 at hι
  simp only [hF, map_one, Circle.coe_one, mul_one, f, V.one_mem, ite_true] at hι
  rw [integral_indicator (dualWindow_isOpen V hv).measurableSet, setIntegral_const, Complex.real_smul] at hι
  have hr : n.real (dualWindow V) * m.real V = 1 := by exact_mod_cast hι
  rwa [mul_comm]

/-- Every compact-open window calibrates exactly the same Haar measure on the concrete dual. -/
theorem windowDualMeasure_independent [T2Space G] [SecondCountableTopology G]
    (U V : Subgroup G) (hu : IsCompact (U : Set G)) (hou : IsOpen (U : Set G))
    (hv : IsCompact (V : Set G)) (hov : IsOpen (V : Set G)) :
    windowDualMeasure m U hu hou = windowDualMeasure m V hv hov := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  have nested (S T : Subgroup G) (hst : S ≤ T) (hs : IsCompact (S : Set G)) (hos : IsOpen (S : Set G))
      (ht : IsCompact (T : Set G)) (hot : IsOpen (T : Set G)) :
      windowDualMeasure m S hs hos = windowDualMeasure m T ht hot := by
    let n := windowDualMeasure m S hs hos
    let p := windowDualMeasure m T ht hot
    let : n.IsHaarMeasure := windowDualMeasure_haar m S hs hos
    let : p.IsHaarMeasure := windowDualMeasure_haar m T ht hot
    have hn := nested_window_mass m S T hst hs hos ht hot
    have hp := nested_window_mass m T T le_rfl ht hot ht hot
    have hreal : n.real (dualWindow T) = p.real (dualWindow T) :=
      mul_left_cancel₀ (compact_open_volume_ne_zero m T ht hot) (hn.trans hp.symm)
    have he : n (dualWindow T) = p (dualWindow T) := by
      simpa only [measureReal_def, ENNReal.ofReal_toReal (dualWindow_isCompact T hot).measure_lt_top.ne] using
        congrArg ENNReal.ofReal hreal
    let K := dualPositiveWindow T ht hot
    exact (Measure.haarMeasure_unique n K).trans ((congrArg (fun t : ℝ≥0∞ => t • Measure.haarMeasure K) he).trans
      (Measure.haarMeasure_unique p K).symm)
  have hw : IsCompact ((U ⊓ V : Subgroup G) : Set G) := hu.inter_right hv.isClosed
  have hwo : IsOpen ((U ⊓ V : Subgroup G) : Set G) := hou.inter hov
  exact (nested (U ⊓ V) U inf_le_left hw hwo hu hou).symm.trans
    (nested (U ⊓ V) V inf_le_right hw hwo hv hov)
end Spriet
