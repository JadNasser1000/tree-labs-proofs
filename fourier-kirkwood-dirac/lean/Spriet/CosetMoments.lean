module
public import Spriet.LocalCharacterTests
public import Spriet.Vertical
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section
noncomputable section
open MeasureTheory Set Submodule
open scoped ComplexConjugate Classical ENNReal
namespace Spriet
variable {G I : Type*} [CommGroup G] [CommGroup I] [TopologicalSpace G] [IsTopologicalGroup G]
variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

def packetCoset (U : Subgroup G) (a : G) : Set G := {x | a⁻¹*x ∈ U}

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem packetCoset_compact (U : Subgroup G) (hc : IsCompact (U : Set G)) (a : G) :
    IsCompact (packetCoset U a) := by
  have h : packetCoset U a = (QuotientGroup.mk' U) ⁻¹' {QuotientGroup.mk a} := by
    ext x
    exact QuotientGroup.eq.symm.trans eq_comm
  rw [h]
  exact compact_quotient_fiber U hc _

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem packetCoset_open (U : Subgroup G) (ho : IsOpen (U : Set G)) (a : G) :
    IsOpen (packetCoset U a) := ho.preimage (continuous_const.mul continuous_id)

variable (m : Measure G) [IsFiniteMeasureOnCompacts m] (U : Subgroup G)
  (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G))
  (T : I →* (G →ₜ* Circle))

include hc ho in
/-- On a group covered by compact-open translates, their character moments determine
any locally square-integrable function. Only separation by the given character family is used. -/
theorem coset_moments_unique (sep : ∀ x y : G, x ≠ y → ∃ i, T i x ≠ T i y)
    {f : G → ℂ} (hf : ∀ a, MemLp f 2 (m.restrict (packetCoset U a)))
    (hv : ∀ a i, ∫ x in packetCoset U a, f x * conj (T i x : ℂ) ∂m = 0) :
    f =ᵐ[m] 0 := by
  have hlocal (a : G) : f =ᵐ[m.restrict (packetCoset U a)] 0 := by
    let E := packetCoset U a
    have he : MeasurableSet E := (packetCoset_open U ho a).measurableSet
    let : CompactSpace E := isCompact_iff_compactSpace.mp (packetCoset_compact U hc a)
    let k := Measure.comap (Subtype.val : E → G) m
    have hm : k.map Subtype.val = m.restrict E := map_comap_subtype_coe he m
    let : IsFiniteMeasure k := ⟨by
      have hh := congrArg (fun n : Measure G => n univ) hm
      simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using
        hh.trans_lt ((by simpa using (packetCoset_compact U hc a).measure_lt_top (μ := m)) :
          (m.restrict E) univ < ⊤)⟩
    let R : I →* C(E, Circle) :=
      { toFun := fun i => ⟨fun x => T i x, (T i).continuous.comp continuous_subtype_val⟩
        map_one' := by apply ContinuousMap.ext; intro x; change T 1 x = 1; rw [map_one]; rfl
        map_mul' := fun i j => by apply ContinuousMap.ext; intro x; change T (i*j) x = _; rw [map_mul]; rfl }
    have hF : MemLp (f ∘ Subtype.val) 2 k := by
      apply (MeasurableEmbedding.subtype_coe he).memLp_map_measure_iff.mp
      simpa [hm] using hf a
    apply (ae_restrict_iff_subtype he).mpr
    apply local_character_unique R k (fun x y h => sep x y (fun h' => h (Subtype.ext h'))) hF
    intro i
    exact (integral_subtype_comap he (fun x => f x * conj (T i x : ℂ))).trans (hv a i)
  obtain ⟨a,ha⟩ := isLindelof_univ.indexed_countable_subcover (packetCoset U)
    (packetCoset_open U ho) (fun x _ => mem_iUnion.mpr ⟨x, by simp [packetCoset]⟩)
  have he := (ae_restrict_iUnion_iff (μ := m) (fun n => packetCoset U (a n)) (fun x => f x = 0)).mpr
    (fun n => hlocal (a n))
  rwa [univ_subset_iff.mp ha, Measure.restrict_univ] at he
include hc ho in
/-- A linear family containing every translated character packet has dense range. -/
theorem dense_of_packet_range {E : Type*} [AddCommGroup E] [Module ℂ E]
    (L : E →ₗ[ℂ] Lp ℂ 2 m) (sep : ∀ x y : G, x ≠ y → ∃ i, T i x ≠ T i y)
    (hp : ∀ a i, ∃ z, L z =ᵐ[m] fun x => if a⁻¹*x ∈ U then (T i x : ℂ) else 0) :
    DenseRange L := by
  change Dense (LinearMap.range L : Set (Lp ℂ 2 m))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.orthogonal_closure]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero ℂ 2 m).symm
  apply coset_moments_unique m U hc ho T sep (fun _ => (Lp.memLp v).restrict _)
  intro a i
  obtain ⟨z,hz⟩ := hp a i
  have h := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self L z) hv
  rw [MeasureTheory.L2.inner_def] at h
  rw [← h, ← integral_indicator (packetCoset_open U ho a).measurableSet]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases h : a⁻¹*x ∈ U <;> simp [packetCoset, Set.indicator, h, hx, RCLike.inner_apply]
end Spriet
