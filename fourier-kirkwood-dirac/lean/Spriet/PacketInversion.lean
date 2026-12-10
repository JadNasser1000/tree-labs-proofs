module
public import Spriet.OpenCharacterExtension

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical ENNReal
namespace Spriet

/-- Fourier inversion on every translated, modulated compact-open coset, before assuming
existence of Plancherel on the ambient group. -/
theorem packet_fourier_inversion {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (m : Measure G) [m.IsHaarMeasure] (U : Subgroup G) (hc : IsCompact (U : Set G))
    (ho : IsOpen (U : Set G)) (a x : G) (b : G →ₜ* Circle) :
    (∫ χ : G →ₜ* Circle,
      (∫ y, (if a⁻¹*y ∈ U then (b y : ℂ) else 0) * conj (χ y : ℂ) ∂m) * (χ x : ℂ)
      ∂(windowDualMeasure m U hc ho)) = if a⁻¹*x ∈ U then (b x : ℂ) else 0 := by
  let n := windowDualMeasure m U hc ho
  let : n.IsHaarMeasure := windowDualMeasure_haar m U hc ho
  let D := dualWindow U
  let z := a⁻¹*x
  let ε : (G →ₜ* Circle) →* Circle :=
    { toFun := fun χ => χ z
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let f := fun χ : G →ₜ* Circle =>
    (if b * χ⁻¹ ∈ D then (b a : ℂ) * conj (χ a : ℂ) * (m.real U : ℂ) else 0) * (χ x : ℂ)
  simp_rw [packet_fourier_integral m U ho.measurableSet]
  change (∫ χ, f χ ∂n) = _
  rw [← integral_mul_left_eq_self f b]
  have shifted (η : G →ₜ* Circle) : f (b*η) =
      ((b x : ℂ) * (m.real U : ℂ)) * (D : Set (G →ₜ* Circle)).indicator (fun t => (ε t : ℂ)) η := by
    have hcan : b * (b * η)⁻¹ = η⁻¹ := by
      rw [mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
    by_cases he : η ∈ D
    · simp only [f, hcan, D.inv_mem_iff, he, ite_true, indicator_of_mem he]
      have phase : b a * ((b*η) a)⁻¹ * (b*η) x = b x * η z := by
        change b a * (b a * η a)⁻¹ * (b x * η x) = b x * η (a⁻¹*x)
        rw [map_mul, map_inv]
        rw [mul_inv_rev, mul_left_comm (b a), mul_inv_cancel, mul_one]
        ac_rfl
      have ph := congrArg (fun t : Circle => (t : ℂ)) phase
      change (b a : ℂ) * conj ((b*η) a : ℂ) * (m.real U : ℂ) * ((b*η) x : ℂ) =
        ((b x : ℂ) * (m.real U : ℂ)) * (η z : ℂ)
      simp only [Circle.coe_mul, Circle.coe_inv_eq_conj] at ph
      calc
        _ = (m.real U : ℂ) * ((b a : ℂ) * conj ((b*η) a : ℂ) * ((b*η) x : ℂ)) := by ring
        _ = _ := by rw [ph]; ring
    · simp [f, he]
  simp_rw [shifted]
  rw [integral_const_mul, subgroup_character_integral n D (dualWindow_isOpen U hc).measurableSet ε]
  have hd : (∀ η ∈ D, ε η = 1) ↔ z ∈ U := open_double_annihilator U ho z
  rw [if_congr hd rfl rfl]
  have hm : m.real U * n.real D = 1 := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_one] using
      congrArg ENNReal.toReal (windowDualMeasure_mass m U hc ho)
  have hm' : (m.real U : ℂ) * (n.real D : ℂ) = 1 := by exact_mod_cast hm
  by_cases hz : z ∈ U
  · change _ = if z ∈ U then _ else _
    simp [hz, mul_assoc, hm']
  · change _ = if z ∈ U then _ else _
    simp [hz]

end Spriet
