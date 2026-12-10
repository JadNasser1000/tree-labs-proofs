module
public import Spriet.CompactComponent
public import Spriet.RealFactorIncidence
public import Pontryagin.ClosedEvaluation
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem dualWindow_closed (C : Subgroup G) : IsClosed (dualWindow C : Set (G →ₜ* Circle)) := by
  have h : (dualWindow C : Set (G →ₜ* Circle)) = ⋂ u : C, {χ | χ u.val = 1} := by
    ext χ
    simp only [mem_iInter]
    exact ⟨fun h u => h u u.property, fun h u hu => h ⟨u,hu⟩⟩
  rw [h]
  exact isClosed_iInter fun u => isClosed_eq (continuous_eval_const u.val) continuous_const

/-- Openness of the annihilator of the identity component forces a compact-open subgroup. -/
theorem openWindow_of_open_component_annihilator
    (ho : IsOpen (dualWindow (Subgroup.connectedComponentOfOne G) : Set (G →ₜ* Circle))) :
    Nonempty (OpenWindows G) := by
  let C := Subgroup.connectedComponentOfOne G
  let D : Subgroup (PontryaginDual G) := dualWindow C
  let ev : G → PontryaginDual (PontryaginDual G) := PontryaginDual.eval
  have he : IsClosedEmbedding ev := ⟨PontryaginDual.isEmbedding_eval G,PontryaginDual.isClosed_range_eval G⟩
  have hk := he.isCompact_preimage (dualWindow_isCompact D ho)
  apply openWindow_of_compact_identity_component
  apply hk.of_isClosed_subset isClosed_connectedComponent
  intro g hg χ hχ
  exact hχ g hg

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]

/-- Spriet's no-window incidence bound for arbitrary primal and dual Haar normalizations. -/
theorem noWindow_incidence_null (m : Measure G) [m.IsHaarMeasure]
    (n : Measure (G →ₜ* Circle)) [n.IsHaarMeasure] (hw : ¬ Nonempty (OpenWindows G)) :
    ∀ᵐ z ∂m.prod n, z.2 z.1 ≠ 1 := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let C := Subgroup.connectedComponentOfOne G
  let D := dualWindow C
  have hzero : n (D : Set (G →ₜ* Circle)) = 0 := by
    by_contra h
    exact hw (openWindow_of_open_component_annihilator
      (subgroup_isOpen_of_haar_pos n D (dualWindow_closed C).measurableSet (pos_iff_ne_zero.mpr h)))
  have hd : ∀ᵐ χ ∂n, χ ∉ D := by
    rw [ae_iff]
    simpa only [Classical.not_not] using (show n {χ | χ ∈ D} = 0 from hzero)
  have hm : IsClosed {z : G × (G →ₜ* Circle) | z.2 z.1 = 1} := isClosed_eq (continuous_eval.comp continuous_swap) continuous_const
  apply (Measure.ae_prod_iff_ae_ae hm.measurableSet.compl).mpr
  change ∀ᵐ g ∂m, ∀ᵐ χ ∂n, χ g ≠ 1
  apply (Measure.ae_ae_comm (μ := m) (ν := n) (p := fun (g : G) (χ : G →ₜ* Circle) => χ g ≠ 1) hm.measurableSet.compl).mpr
  filter_upwards [hd] with χ hχ
  rw [ae_iff]
  simp only [Classical.not_not]
  change m (χ.toMonoidHom.ker : Set G) = 0
  by_contra h
  have hc : IsClosed (χ.toMonoidHom.ker : Set G) := isClosed_eq χ.continuous continuous_const
  have ho := subgroup_isOpen_of_haar_pos m χ.toMonoidHom.ker hc.measurableSet (pos_iff_ne_zero.mpr h)
  have hs := (show IsClopen (χ.toMonoidHom.ker : Set G) from ⟨hc,ho⟩).connectedComponent_subset χ.toMonoidHom.ker.one_mem
  exact hχ (fun _ hg => hs hg)
end Spriet
