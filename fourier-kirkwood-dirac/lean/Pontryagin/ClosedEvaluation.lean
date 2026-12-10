module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Pontryagin.Basic
public import Pontryagin.EvalInjective
public import Pontryagin.Mathlib.Topology

@[expose] public section

noncomputable section

open Function MeasureTheory Topology

namespace PontryaginDual

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

theorem eval_injective_to_bidual : Injective (eval : G → PontryaginDual (PontryaginDual G)) :=
  eval_injective_aux G

theorem isInducing_eval : IsInducing (eval : G → PontryaginDual (PontryaginDual G)) :=
  isInducing_eval_aux G

theorem isEmbedding_eval : IsEmbedding (eval : G → PontryaginDual (PontryaginDual G)) :=
  ⟨isInducing_eval G, eval_injective_to_bidual G⟩

theorem isClosed_range_eval :
    IsClosed (Set.range (eval : G → PontryaginDual (PontryaginDual G))) := by
  
  let H : Subgroup (PontryaginDual (PontryaginDual G)) :=
    ((eval (A := G)).toMonoidHom.range).copy
      (Set.range (eval : G → PontryaginDual (PontryaginDual G)))
      (by rw [MonoidHom.coe_range]; rfl)
  have : LocallyCompactSpace H :=
    ((isEmbedding_eval G).toHomeomorph).locallyCompactSpace_iff.mp inferInstance
  simpa [H, Subgroup.coe_copy] using Subgroup.isClosed_of_locallyCompactSpace H

end PontryaginDual
