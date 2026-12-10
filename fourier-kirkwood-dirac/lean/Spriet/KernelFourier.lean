module
public import Spriet.KernelPartial
public import Spriet.Rectangles

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate

namespace Spriet

/-- Given the one-variable Fourier–Plancherel operator with its integral normalization,
the constructed product isometry has the inverse-sign integral on each integrable row,
outside a shared null set of output coordinates. -/
theorem partialFourier_integrable_rows {X G : Type*} [MeasurableSpace X] [CommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [MeasurableSpace (G →ₜ* Circle)]
    {μ : Measure X} {m : Measure G} {n : Measure (G →ₜ* Circle)}
    [SFinite μ] [SFinite m] [SFinite n] {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 m)) (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 n)
    (hF : ∀ f : Lp ℂ 2 m, Integrable (fun y => f y) m →
      F f =ᵐ[n] fun χ => ∫ y, f y * conj (χ y : ℂ) ∂m)
    (K : Lp ℂ 2 (μ.prod m)) :
    ∀ᵐ x ∂μ, Integrable (fun y => K (x, y)) m →
      ∀ᵐ χ ∂n, partialKernelUnitary b F K (x, χ) = ∫ y, K (x, y) * (χ y : ℂ) ∂m := by
  let L := partialKernelUnitary b F K
  filter_upwards [kernelRow_ae K, kernelRow_ae L, partialKernelUnitary_row b F K] with x hK hL hrow
  intro hi
  have hri : Integrable (fun y => kernelRow K x y) m :=
    hi.norm.mono' (Lp.aestronglyMeasurable _) (hK.mono fun y hy => by simp [hy])
  have h := hF (kernelRow K x) hri
  change kernelRow L x = F (kernelRow K x) at hrow
  rw [hrow] at hL
  filter_upwards [hL, h] with χ hχ hχ'
  have he : conj (L (x, χ)) = ∫ y, kernelRow K x y * conj (χ y : ℂ) ∂m := hχ.symm.trans hχ'
  have hc := congrArg (starRingEnd ℂ) he
  rw [Complex.conj_conj, ← integral_conj] at hc
  refine hc.trans (integral_congr_ae ?_)
  filter_upwards [hK] with y hy
  rw [hy, map_mul, Complex.conj_conj, Complex.conj_conj]

end Spriet
