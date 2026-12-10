module
public import Spriet.CharacteristicHaar
public import Spriet.Vertical
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
@[expose] public section
noncomputable section
open MeasureTheory Set Submodule
open scoped ComplexConjugate Classical
namespace Spriet
section Patch
variable {X I J : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [CommGroup I]
variable (k : Measure X) [IsFiniteMeasureOnCompacts k] (T : I →* C(X,Circle))

/-- Vanishing moments on a single compact measurable slice. -/
theorem compact_patch_unique (sep : ∀ x y : X, x ≠ y → ∃ i, T i x ≠ T i y)
    {E : Set X} (hE : IsCompact E) {w : X → ℂ} (hw : MemLp w 2 (k.restrict E))
    (h : ∀ i, ∫ x in E, w x * conj (T i x : ℂ) ∂k = 0) : w =ᵐ[k.restrict E] 0 := by
  have he := hE.measurableSet
  let : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let v := Measure.comap (Subtype.val : E → X) k
  have hm : v.map Subtype.val = k.restrict E := map_comap_subtype_coe he k
  let : IsFiniteMeasure v := ⟨by
    have hh := congrArg (fun n : Measure X => n univ) hm
    simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using
      hh.trans_lt ((by simpa using hE.measure_lt_top (μ := k)) : (k.restrict E) univ < ⊤)⟩
  let R : I →* C(E, Circle) :=
    { toFun := fun i => ⟨fun x => T i x, (T i).continuous.comp continuous_subtype_val⟩
      map_one' := by apply ContinuousMap.ext; intro x; change T 1 x = 1; rw [map_one]; rfl
      map_mul' := fun i j => by apply ContinuousMap.ext; intro x; change T (i*j) x = _; rw [map_mul]; rfl }
  apply (ae_restrict_iff_subtype he).mpr
  apply local_character_unique R v (fun x y hxy => sep x y (fun h' => hxy (Subtype.ext h')))
  · apply (MeasurableEmbedding.subtype_coe he).memLp_map_measure_iff.mp
    simpa [hm] using hw
  intro i
  exact (integral_subtype_comap he (fun x => w x * conj (T i x : ℂ))).trans (h i)

/-- Countably many compact character patches synthesize every L² function supported on
their union. Overlaps require no disjointness assumptions. -/
theorem complex_patch_synthesis [Countable J] (sep : ∀ x y : X, x ≠ y → ∃ i, T i x ≠ T i y)
    (E : J → Set X) (hc : ∀ j, IsCompact (E j)) (v : J × I → Lp ℂ 2 k)
    (hv : ∀ j i, v (j,i) =ᵐ[k] (E j).indicator (fun x => (T i x : ℂ)))
    (f : Lp ℂ 2 k) (hs : ∀ᵐ x ∂k, (∀ j, x ∉ E j) → f x = 0) :
    f ∈ (span ℂ (range v)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro w hw
  have hl (j : J) : (fun x => w x) =ᵐ[k.restrict (E j)] 0 := by
    apply compact_patch_unique k T sep (hc j) ((Lp.memLp w).restrict _)
    intro i
    have hi := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self (f := v) (j,i))) hw
    rw [MeasureTheory.L2.inner_def] at hi
    rw [← hi, ← integral_indicator (hc j).measurableSet]
    apply integral_congr_ae
    filter_upwards [hv j i] with x hx
    by_cases h : x ∈ E j <;> simp [hx, Set.indicator,h,RCLike.inner_apply]
  have hall : ∀ᵐ x ∂k, ∀ j, x ∈ E j → w x = 0 :=
    ae_all_iff.mpr fun j => (ae_restrict_iff' (hc j).measurableSet).mp (hl j)
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hs,hall] with x hf hw'
  by_cases h : ∃ j, x ∈ E j
  · obtain ⟨j,hj⟩ := h
    simp [hw' j hj]
  · simp [hf (not_exists.mp h)]
end Patch

section Real
variable {X : Type*} [MeasurableSpace X] [Group X] [MeasurableInv X]
  (k : Measure X) [k.IsInvInvariant]

/-- Conjugation after reversal of the two Weyl phase coordinates. -/
def hermitianFlip : Lp ℂ 2 k →L[ℝ] Lp ℂ 2 k :=
  (Complex.conjCLE.toContinuousLinearMap.compLpL 2 k).comp
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ Inv.inv (Measure.measurePreserving_inv k)).toContinuousLinearMap
theorem hermitianFlip_ae (f : Lp ℂ 2 k) : hermitianFlip k f =ᵐ[k] fun x => conj (f x⁻¹) := by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2) (Lp.compMeasurePreserving Inv.inv (Measure.measurePreserving_inv k) f),
    Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_inv k)] with x hx hy
  exact hx.trans (congrArg (starRingEnd ℂ) hy)

theorem hermitianFlip_continuous : Continuous (hermitianFlip k) :=
  (hermitianFlip k).continuous

theorem hermitianFlip_add (f g : Lp ℂ 2 k) : hermitianFlip k (f+g) = hermitianFlip k f + hermitianFlip k g := by
  exact map_add _ _ _

theorem hermitianFlip_smul (c : ℂ) (f : Lp ℂ 2 k) :
    hermitianFlip k (c • f) = conj c • hermitianFlip k f := by
  apply Lp.ext
  filter_upwards [hermitianFlip_ae k (c • f), Lp.coeFn_smul (conj c) (hermitianFlip k f),
    hermitianFlip_ae k f, (Measure.measurePreserving_inv k).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with x hx hy hF hcf
  change (c • f) x⁻¹ = c * f x⁻¹ at hcf
  rw [hx,hy]
  change conj ((c • f) x⁻¹) = conj c * hermitianFlip k f x
  rw [hF,hcf,map_mul]

/-- A Hermitian function in the complex closed span of Hermitian generators lies in
their real closed span. The involution here acts on the actual L² phase-space functions. -/
theorem real_patch_synthesis {P : Set (Lp ℂ 2 k)}
    (hP : ∀ x ∈ P, hermitianFlip k x = x) (f : Lp ℂ 2 k)
    (hf : hermitianFlip k f = f) (hc : f ∈ (span ℂ P).topologicalClosure) :
    f ∈ (span ℝ P).topologicalClosure := by
  let W := (span ℝ P).topologicalClosure
  let C := {x : Lp ℂ 2 k | ∀ c : ℂ, c • x + conj c • hermitianFlip k x ∈ W}
  have hC : IsClosed C := by
    change IsClosed {x : Lp ℂ 2 k | ∀ c : ℂ, c • x + conj c • hermitianFlip k x ∈ W}
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro c
    exact (span ℝ P).isClosed_topologicalClosure.preimage
      ((continuous_const_smul c).add (continuous_const_smul (conj c) |>.comp (hermitianFlip_continuous k)))
  have hsub : (span ℂ P : Set (Lp ℂ 2 k)) ⊆ C := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro c
      rw [hP y hy,← add_smul,Complex.add_conj]
      change (2*c.re : ℝ) • y ∈ W
      exact W.smul_mem _ ((span ℝ P).le_topologicalClosure (subset_span hy))
    | zero => intro c; simp only [map_zero,smul_zero,add_zero]; exact W.zero_mem
    | add x y _ _ hx hy =>
      intro c
      rw [hermitianFlip_add, smul_add, smul_add,add_add_add_comm]
      exact W.add_mem (hx c) (hy c)
    | smul a x _ hx =>
      intro c
      rw [hermitianFlip_smul,smul_smul,smul_smul,← map_mul]
      exact hx (c*a)
  have h := closure_minimal hsub hC hc ((1/2 : ℝ) : ℂ)
  rw [hf, Complex.conj_ofReal, ← add_smul, ← Complex.ofReal_add] at h
  norm_num at h
  exact h
end Real
end Spriet
