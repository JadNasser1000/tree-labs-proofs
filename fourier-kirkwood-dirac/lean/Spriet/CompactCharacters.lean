module
public import Spriet.HaarVectors
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
noncomputable section
open MeasureTheory Set Submodule
open scoped ComplexConjugate Classical ENNReal

namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Continuous character functions with their complex values. -/
def charMap (χ : G →ₜ* Circle) : C(G, ℂ) :=
  ⟨fun x => χ x, continuous_subtype_val.comp χ.continuous⟩

/-- The character polynomials form a self-adjoint algebra. -/
def charAlgebra : StarSubalgebra ℂ C(G, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (charMap (G := G)))
  star_mem' := by
    change Algebra.adjoin ℂ (range charMap) ≤ star (Algebra.adjoin ℂ (range charMap))
    apply Algebra.adjoin_le
    rintro _ ⟨χ, rfl⟩
    exact Algebra.subset_adjoin ⟨χ⁻¹, by ext x; exact Circle.coe_inv_eq_conj _⟩

theorem charAlgebra_span :
    (charAlgebra (G := G)).toSubalgebra.toSubmodule = span ℂ (range charMap) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨1, ?_⟩ ?_ hx
  · ext x; rfl
  rintro _ _ _ _ ⟨χ, rfl⟩ ⟨η, rfl⟩
  exact ⟨χ * η, rfl⟩

variable [CompactSpace G]

theorem dense_charMap_span (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    (span ℂ (range (charMap (G := G)))).topologicalClosure = ⊤ := by
  have hs : (charAlgebra (G := G)).SeparatesPoints := by
    intro x y h
    obtain ⟨χ, hχ⟩ := sep x y h
    exact ⟨_, ⟨charMap χ, Algebra.subset_adjoin ⟨χ, rfl⟩, rfl⟩, fun he => hχ (Subtype.ext he)⟩
  rw [← charAlgebra_span]
  exact congrArg (fun A : StarSubalgebra ℂ C(G, ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs)

variable [MeasurableSpace G] [BorelSpace G] (m : Measure G) [IsFiniteMeasure m]

def charVector (χ : G →ₜ* Circle) : Lp ℂ 2 m := ContinuousMap.toLp 2 m ℂ (charMap χ)

theorem charVector_ae (χ : G →ₜ* Circle) : charVector m χ =ᵐ[m] fun x => (χ x : ℂ) :=
  (charMap χ).coeFn_toLp m

theorem dense_charVector_span [T2Space G] [m.WeaklyRegular]
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    (span ℂ (range (charVector m))).topologicalClosure = ⊤ := by
  convert! (ContinuousMap.toLp_denseRange ℂ m ℂ (by simp : (2 : ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule
    (dense_charMap_span sep)
  rw [map_span]
  unfold charVector
  rw [range_comp']
  simp only [ContinuousLinearMap.coe_coe]

variable [IsTopologicalGroup G] [m.IsMulLeftInvariant] [IsProbabilityMeasure m]

theorem orthonormal_charVector : Orthonormal ℂ (charVector m) := by
  rw [orthonormal_iff_ite]
  intro χ η
  rw [charVector, charVector, ContinuousMap.inner_toLp]
  let θ : G →* Circle := η.toMonoidHom * χ.toMonoidHom⁻¹
  have ht := subgroup_character_integral m (⊤ : Subgroup G) MeasurableSet.univ θ
  have he (x : G) : (θ x : ℂ) = charMap η x * conj (charMap χ x) := by
    exact congrArg ((η x : ℂ) * ·) (Circle.coe_inv_eq_conj (χ x))
  simp only [Subgroup.coe_top, Set.indicator_univ, Subgroup.mem_top, forall_const] at ht
  simp_rw [← he]
  rw [ht]
  by_cases h : χ = η
  · subst η
    simp [θ]
  · have hn : ¬∀ u : G, θ u = 1 := by
      intro hh
      apply h
      ext x : 1
      exact ((mul_inv_eq_one.mp (hh x))).symm
    simp [hn, h]

/-- Actual compact Fourier basis whenever its continuous characters separate group elements. -/
def compactCharBasis [T2Space G] [m.WeaklyRegular]
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    HilbertBasis (G →ₜ* Circle) ℂ (Lp ℂ 2 m) :=
  HilbertBasis.mk (orthonormal_charVector m) (dense_charVector_span m sep).ge

theorem compactCharBasis_coeff [T2Space G] [m.WeaklyRegular]
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (f : Lp ℂ 2 m) (χ : G →ₜ* Circle) :
    (compactCharBasis m sep).repr f χ = ∫ x, f x * conj (χ x : ℂ) ∂m := by
  rw [HilbertBasis.repr_apply_apply]
  change inner ℂ ((HilbertBasis.mk _ _) χ) f = _
  rw [HilbertBasis.coe_mk, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [charVector_ae m χ] with x hx
  simp [hx, RCLike.inner_apply]

end Spriet
