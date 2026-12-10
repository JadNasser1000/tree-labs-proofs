module
public import Spriet.CompactPatchSynthesis
@[expose] public section
noncomputable section
open MeasureTheory Set Submodule
open scoped ComplexConjugate Classical
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G]

abbrev OpenWindows (G : Type*) [CommGroup G] [TopologicalSpace G] :=
  {U : Subgroup G // IsCompact (U : Set G) ∧ IsOpen (U : Set G)}

theorem countable_openWindows [SecondCountableTopology G] : Countable (OpenWindows G) := by
  let f : OpenWindows G → {s : Set G // IsCompact s ∧ IsOpen s} := fun U => ⟨U.1,U.2⟩
  let : Countable {s : Set G // IsCompact s ∧ IsOpen s} := (countable_compact_opens G).to_subtype
  exact Function.Injective.countable (f := f) (fun U V h => Subtype.ext (SetLike.coe_injective (congrArg Subtype.val h)))

def rectangleTests : (G × (G →ₜ* Circle)) →* C(G × (G →ₜ* Circle),Circle) where
  toFun i := ⟨fun z => z.2 i.1 * (i.2 z.1)⁻¹,
    ((continuous_eval_const i.1).comp continuous_snd).mul (i.2.continuous.comp continuous_fst).inv⟩
  map_one' := by apply ContinuousMap.ext; intro z; change z.2 1 * (1 : Circle)⁻¹ = 1; simp
  map_mul' i j := by
    apply ContinuousMap.ext
    intro z
    change z.2 (i.1*j.1) * ((i.2 z.1)*(j.2 z.1))⁻¹ = _
    rw [map_mul,mul_inv_rev]
    change _ = (z.2 i.1 * (i.2 z.1)⁻¹) * (z.2 j.1 * (j.2 z.1)⁻¹)
    ac_rfl

theorem rectangleTests_separate (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (x y : G × (G →ₜ* Circle)) (h : x ≠ y) :
    ∃ i, rectangleTests i x ≠ rectangleTests i y := by
  by_cases h₁ : x.1 = y.1
  · have h₂ : x.2 ≠ y.2 := fun e => h (Prod.ext h₁ e)
    obtain ⟨a,ha⟩ := DFunLike.ne_iff.mp h₂
    refine ⟨(a,1), ?_⟩
    change x.2 a * (1 : Circle)⁻¹ ≠ y.2 a * (1 : Circle)⁻¹
    simpa only [inv_one,mul_one] using ha
  · obtain ⟨η,hη⟩ := sep _ _ h₁
    refine ⟨(1,η), ?_⟩
    change x.2 1 * (η x.1)⁻¹ ≠ y.2 1 * (η y.1)⁻¹
    simpa only [map_one,one_mul,ne_eq,inv_inj] using hη

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

def haarProjectorFamily (i : OpenWindows G × (G × (G →ₜ* Circle))) : HSOperators m b :=
  let v := windowHaarPacket m i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2
  kernelToHS b (rankKernel v v)

variable (n : Measure (G →ₜ* Circle)) [n.IsHaarMeasure]
  (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 n)

/-- Global Hilbert–Schmidt real synthesis by actual normalized Haar projectors. The two
Fourier-domain conditions on the input and the separation hypothesis are explicit. -/
theorem incidence_haar_real_synthesis (K : OpenWindows G)
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (hF : ∀ f : Lp ℂ 2 m, Integrable (fun x => f x) m → F f =ᵐ[n] groupFourierIntegral m f)
    (A : HSOperators m b) :
    letI : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
    letI : SecondCountableTopology (G →ₜ* Circle) :=
      (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
    let X := operatorCharacteristic m b n F
    (∀ᵐ z ∂m.prod n, z.2 z.1 ≠ 1 → X A z = 0) →
    (∀ᵐ z ∂m.prod n, X A z⁻¹ = conj (X A z)) →
    A ∈ (span ℝ (range (haarProjectorFamily m b))).topologicalClosure := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  intro X hs hh
  let p := m.prod n
  let E := fun U : OpenWindows G => (U.1 : Set G) ×ˢ (dualWindow U.1 : Set (G →ₜ* Circle))
  let v := fun i => X (haarProjectorFamily m b i)
  have hv (U : OpenWindows G) (i : G × (G →ₜ* Circle)) :
      v (U,i) =ᵐ[p] (E U).indicator (fun z => (rectangleTests i z : ℂ)) := by
    have h := characteristic_haar_rectangle m U.1 U.2.1 U.2.2 b n F hF i.1 i.2
    refine h.trans (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases he : z.1 ∈ U.1 ∧ z.2 ∈ dualWindow U.1
    · rw [ite_eq_left he, indicator_of_mem (show z ∈ E U from he)]
      change _ = ((z.2 i.1 * (i.2 z.1)⁻¹ : Circle) : ℂ)
      rw [Circle.coe_mul,Circle.coe_inv_eq_conj]
    · rw [ite_eq_right he, indicator_of_notMem (show z ∉ E U from he)]
  have flip (U : OpenWindows G) (i : G × (G →ₜ* Circle)) : hermitianFlip p (v (U,i)) = v (U,i) := by
    apply Lp.ext
    filter_upwards [hermitianFlip_ae p (v (U,i)),hv U i,
      (Measure.measurePreserving_inv p).quasiMeasurePreserving.ae (hv U i)] with z hz h h'
    change v (U,i) z⁻¹ = _ at h'
    rw [hz,h,h']
    have hin : z⁻¹ ∈ E U ↔ z ∈ E U :=
      and_congr U.1.inv_mem_iff (dualWindow U.1).inv_mem_iff
    by_cases he : z ∈ E U
    · rw [indicator_of_mem he,indicator_of_mem (hin.mpr he)]
      change conj ((z.2⁻¹ i.1 * (i.2 z.1⁻¹)⁻¹ : Circle) : ℂ) = ((z.2 i.1 * (i.2 z.1)⁻¹ : Circle) : ℂ)
      rw [← Circle.coe_inv_eq_conj,map_inv]
      apply congrArg (fun q : Circle => (q : ℂ))
      change (((z.2 i.1)⁻¹ * ((i.2 z.1)⁻¹)⁻¹)⁻¹ : Circle) = _
      simp [mul_comm]
    · simp [indicator_of_notMem he,indicator_of_notMem (fun hmem => he (hin.mp hmem))]
  have hflip : hermitianFlip p (X A) = X A := by
    apply Lp.ext
    filter_upwards [hermitianFlip_ae p (X A),hh] with z h₁ h₂
    rw [h₁,h₂,Complex.conj_conj]
  let : Countable (OpenWindows G) := countable_openWindows
  have hcomp := complex_patch_synthesis p rectangleTests (rectangleTests_separate sep)
    E (fun U => U.2.1.prod (dualWindow_isCompact U.1 U.2.2)) v hv (X A) (by
      filter_upwards [hs,ae_incidence_iff_rectangle m n K.1 K.2.1 K.2.2] with z hz hcov
      intro hall
      apply hz
      intro hone
      obtain ⟨U,hc,ho,hg,hχ⟩ := hcov.mp hone
      exact hall ⟨U,hc,ho⟩ ⟨hg,hχ⟩)
  have hreal := real_patch_synthesis p (P := range v) (by rintro _ ⟨⟨U,i⟩,rfl⟩; exact flip U i) (X A) hflip hcomp
  let L := X.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hclosed : IsClosed (L ⁻¹' ((span ℝ (range (haarProjectorFamily m b))).topologicalClosure : Set (HSOperators m b))) :=
    (span ℝ _).isClosed_topologicalClosure.preimage L.continuous
  have hsub : (span ℝ (range v) : Set (Lp ℂ 2 p)) ⊆ L ⁻¹' ((span ℝ (range (haarProjectorFamily m b))).topologicalClosure : Set _) := by
    intro u hu
    change L u ∈ (span ℝ (range (haarProjectorFamily m b))).topologicalClosure
    apply (span ℝ _).le_topologicalClosure
    apply (Submodule.span_le.mpr ?_ : span ℝ (range v) ≤ (span ℝ (range (haarProjectorFamily m b))).comap L.toLinearMap) hu
    rintro _ ⟨i,rfl⟩
    change X.symm (X (haarProjectorFamily m b i)) ∈ span ℝ (range (haarProjectorFamily m b))
    rw [X.symm_apply_apply]
    exact subset_span (mem_range_self _)
  have hlast := closure_minimal hsub hclosed hreal
  change X.symm (X A) ∈ (span ℝ (range (haarProjectorFamily m b))).topologicalClosure at hlast
  rwa [X.symm_apply_apply] at hlast

/-- The Weyl transform for a compact-open window with separating characters. -/
def windowCharacteristic (K : OpenWindows G)
    (sep : ∀ x y : K.1, x ≠ y → ∃ χ : K.1 →ₜ* Circle, χ x ≠ χ y) :
    HSOperators m b ≃ₗᵢ[ℂ] Lp ℂ 2 (m.prod (windowDualMeasure m K.1 K.2.1 K.2.2)) := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : (windowDualMeasure m K.1 K.2.1 K.2.2).IsHaarMeasure := windowDualMeasure_haar m K.1 K.2.1 K.2.2
  exact operatorCharacteristic m b _ (windowPlancherel m K.1 K.2.1 K.2.2 sep)

/-- On a group with an open profinite subgroup, the two characteristic-function
conditions imply real Hilbert–Schmidt synthesis without an assumed Fourier theorem. -/
theorem profinite_window_incidence_synthesis (K : OpenWindows G) [TotallyDisconnectedSpace K.1]
    (A : HSOperators m b) :
    letI : CompactSpace K.1 := isCompact_iff_compactSpace.mp K.2.1
    let X := windowCharacteristic m b K profinite_characters_separate
    let p := m.prod (windowDualMeasure m K.1 K.2.1 K.2.2)
    (∀ᵐ z ∂p, z.2 z.1 ≠ 1 → X A z = 0) →
    (∀ᵐ z ∂p, X A z⁻¹ = conj (X A z)) →
    A ∈ (span ℝ (range (haarProjectorFamily m b))).topologicalClosure := by
  let : CompactSpace K.1 := isCompact_iff_compactSpace.mp K.2.1
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : (windowDualMeasure m K.1 K.2.1 K.2.2).IsHaarMeasure := windowDualMeasure_haar m K.1 K.2.1 K.2.2
  exact incidence_haar_real_synthesis m b _ (windowPlancherel m K.1 K.2.1 K.2.2 profinite_characters_separate) K
    (open_window_separates K.1 K.2.2 profinite_characters_separate)
    (windowPlancherel_integrable m K.1 K.2.1 K.2.2 profinite_characters_separate) A

end Spriet
