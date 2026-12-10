module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Circle

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate Classical

namespace Spriet

/-- Orthogonality on a measurable subgroup for the ambient invariant measure. -/
theorem subgroup_character_integral {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (U : Subgroup G) (hU : MeasurableSet (U : Set G)) (χ : G →* Circle) :
    (∫ x, (U : Set G).indicator (fun y => (χ y : ℂ)) x ∂μ) =
      if ∀ u ∈ U, χ u = 1 then (μ.real (U : Set G) : ℂ) else 0 := by
  classical
  let f := (U : Set G).indicator (fun y => (χ y : ℂ))
  by_cases h : ∀ u ∈ U, χ u = 1
  · rw [ite_eq_left h, integral_indicator hU]
    have he : (fun y => (χ y : ℂ)) =ᵐ[μ.restrict (U : Set G)] fun _ => (1 : ℂ) :=
      (ae_restrict_mem hU).mono fun y hy => by simp [h y hy]
    rw [integral_congr_ae he, setIntegral_const]
    simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨u, hu, hn⟩ := h
    have hs (x : G) : f (u * x) = (χ u : ℂ) * f x := by
      by_cases hx : x ∈ U
      · simp [f, hx, U.mul_mem hu hx]
      · have hux : u * x ∉ U := fun hm => hx ((U.mul_mem_cancel_left hu).mp hm)
        simp [f, hx, hux]
    have hmul : (χ u : ℂ) * (∫ x, f x ∂μ) = ∫ x, f x ∂μ := by
      rw [← integral_const_mul]
      simp_rw [← hs]
      exact integral_mul_left_eq_self f u
    have hn' : (χ u : ℂ) ≠ 1 := fun he => hn (Subtype.ext he)
    by_contra hne
    exact hn' ((mul_eq_right₀ hne).mp hmul)

/-- The normalized matrix coefficient of a translated, modulated subgroup indicator for
the order modulation-after-translation. The scalar normalization is the squared vector norm. -/
theorem haar_vector_coefficient {G : Type*} [CommGroup G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (U : Subgroup G) (hU : MeasurableSet (U : Set G)) (hvol : μ.real (U : Set G) ≠ 0)
    (a g : G) (b χ : G →* Circle) :
    let ψ := fun x : G => if a⁻¹ * x ∈ U then (b x : ℂ) else 0
    (∫ x, conj (ψ x) * (χ x : ℂ) * ψ (g⁻¹ * x) ∂μ) / (μ.real (U : Set G) : ℂ) =
      if g ∈ U ∧ ∀ u ∈ U, χ u = 1 then (χ a : ℂ) * conj (b g : ℂ) else 0 := by
  classical
  intro ψ
  let F := fun x => conj (ψ x) * (χ x : ℂ) * ψ (g⁻¹ * x)
  let c := (χ a : ℂ) * conj (b g : ℂ)
  have cancel (x : G) : a⁻¹ * (g⁻¹ * (a * x)) = g⁻¹ * x := by
    rw [mul_left_comm g⁻¹ a, inv_mul_cancel_left]
  change (∫ x, F x ∂μ) / _ = _
  rw [← integral_mul_left_eq_self F a]
  by_cases hg : g ∈ U
  · have hs (x : G) : F (a * x) = c * (U : Set G).indicator (fun y => (χ y : ℂ)) x := by
      by_cases hx : x ∈ U
      · have hx' := U.mul_mem (U.inv_mem hg) hx
        simp only [F, ψ, c, inv_mul_cancel_left, cancel, hx, hx', ite_true, Set.indicator_of_mem hx]
        simp only [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
        congr 1
        rw [b.map_mul g⁻¹ (a * x), b.map_inv, χ.map_mul]
        calc
          _ = ((b (a * x))⁻¹ * b (a * x)) * ((χ a * (b g)⁻¹) * χ x) := by ac_rfl
          _ = _ := by simp
      · simp [F, ψ, hx]
    simp_rw [hs]
    rw [integral_const_mul, subgroup_character_integral μ U hU χ]
    by_cases hχ : ∀ u ∈ U, χ u = 1
    · rw [ite_eq_left hχ, ite_eq_left ⟨hg, hχ⟩]
      exact mul_div_cancel_right₀ c (by exact_mod_cast hvol)
    · simp [hg, hχ]
  · have hs (x : G) : F (a * x) = 0 := by
      by_cases hx : x ∈ U
      · have hx' : g⁻¹ * x ∉ U := by
          intro hh
          exact hg ((U.inv_mem_iff.mp ((U.mul_mem_cancel_right hx).mp hh)))
        simp [F, ψ, cancel, hx']
      · simp [F, ψ, hx]
    simp [hs, hg]

/-- Compact openness supplies the nonzero volume required by the normalized coefficient. -/
theorem compact_open_volume_ne_zero {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (U : Subgroup G) (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G)) :
    μ.real (U : Set G) ≠ 0 :=
  ENNReal.toReal_ne_zero.mpr ⟨ho.measure_ne_zero μ ⟨1, U.one_mem⟩, hc.measure_lt_top.ne⟩

end Spriet
