module
public import Global.WindowLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace TopologicalSpace
open scoped Topology Classical
namespace Spriet.Global
universe u
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem shrinking_separates (U : ℕ → Subgroup G) (uo : ∀ n, IsOpen (U n : Set G))
    (separates : ∀ g : G, (∀ n, g ∈ U n) → g = 1)
    (V : Subgroup G) (x y : V) (hxy : x ≠ y) : ∃ χ : V →ₜ* Circle, χ x ≠ χ y := by
  by_contra! h
  apply hxy
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply separates
  intro n
  apply (open_double_annihilator (U n) (uo n) _).mp
  intro χ _
  let γ : V →ₜ* Circle := ⟨χ.toMonoidHom.comp V.subtype,χ.continuous.comp continuous_subtype_val⟩
  have he : χ x = χ y := h γ
  simp [he]

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem weyl_identity (A : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) :
    conjugate (weyl m 1 1).toContinuousLinearMap A = A := by
  have e : (weyl m 1 1).toContinuousLinearMap = ContinuousLinearMap.id ℂ (Lp ℂ 2 m) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [weyl_ae m 1 1 x] with z hz
    change weyl m 1 1 x z = x z
    change weyl m 1 1 x z = (1 : ℂ) * x ((1 : G)⁻¹*z) at hz
    simpa only [one_mul,inv_one] using hz
  simp [conjugate,e,ContinuousLinearMap.adjoint_id]

omit [LocallyCompactSpace G] [T2Space G] in
theorem window_probability (U V : Subgroup G) (uc : IsCompact (U : Set G)) (vo : IsOpen (V : Set G)) :
    ∃ μ : Measure (acting U V), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp uc
  let : CompactSpace (dualWindow V) := isCompact_iff_compactSpace.mp (dualWindow_isCompact V vo)
  let : CompactSpace (acting U V) := inferInstanceAs (CompactSpace (U × dualWindow V))
  let : SecondCountableTopology U := (Topology.IsInducing.subtypeVal (t := (U : Set G))).secondCountableTopology
  let : BorelSpace (acting U V) := inferInstanceAs (BorelSpace (U × dualWindow V))
  let S : PositiveCompacts (acting U V) := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  exact ⟨Measure.haarMeasure S,inferInstance,⟨Measure.haarMeasure_self (K₀ := S)⟩⟩

/-- On groups with exhaustive increasing upper windows and separating decreasing lower
windows the state approximation needs no character-separation or stabilizer hypothesis. -/
theorem exhaustive_state_approximation {B : Type*} [Countable B] (b : HilbertBasis B ℂ (Lp ℂ 2 m))
    (U V : ℕ → Subgroup G) (uc : ∀ n, IsCompact (U n : Set G)) (uo : ∀ n, IsOpen (U n : Set G))
    (vc : ∀ n, IsCompact (V n : Set G)) (vo : ∀ n, IsOpen (V n : Set G))
    (hu : Antitone U) (hv : Monotone V) (hUV : ∀ n, U n ≤ V n)
    (hsmall : ∀ g : G, (∀ n, g ∈ U n) → g = 1) (hbig : ∀ g : G, ∃ n, g ∈ V n)
    (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
      IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H)
    (A : HSOperators m b) (ha : (hsUnderlying b A).IsPositive)
    (hA : kdPositive m (V 0) (vc 0) (vo 0) (shrinking_separates U uo hsmall (V 0)) b A)
    (ht : HasSum (fun k => (inner ℂ (b k) (hsUnderlying b A (b k))).re) 1) :
    ∃ T : ℕ → Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m,
      (∀ n, finiteAtoms (pureClass m (V 0) (vc 0) (vo 0) (shrinking_separates U uo hsmall (V 0)) b) 1 (T n)) ∧
      Tendsto (fun n => Eq12.nuclearNorm (hsUnderlying b A - T n)) atTop (𝓝 0) := by
  let f (n : ℕ) : Fintype (Eq12.Block (U n) (V n)) := @Fintype.ofFinite _ (Eq12.block_finite (U n) (V n) (uo n) (vc n))
  choose μ hμ hp using fun n => window_probability (U n) (V n) (uc n) (vo n)
  apply conditional_state_approximation m b U V uc uo vc vo hUV (fun n => shrinking_separates U uo hsmall (V n))
    hu hv chain μ A ha hA ht
  intro s ζ hs hζ
  have he : ζ = 1 := by
    ext x : 1
    obtain ⟨n,hx⟩ := hbig x
    exact hζ n x hx
  rw [hsmall s hs,he]
  exact weyl_identity m _

end Spriet.Global
