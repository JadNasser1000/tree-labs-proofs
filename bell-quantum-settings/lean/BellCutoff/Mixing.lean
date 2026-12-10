module
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Filter

@[expose] public section
open Filter Set Topology
namespace BellCutoff

/-- A finite list of strict inequalities persists under one common positive
mixture. The direction may have arbitrarily negative coordinates. -/
theorem common_mixture {ι : Type*} [Finite ι] (a b : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, 0 < (1-t)*a i + t*b i := by
  have H (i : ι) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (1-t)*a i + t*b i := by
    have hc : Continuous (fun t : ℝ => (1-t)*a i + t*b i) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (lt_mem_nhds (by simpa using ha i))
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 < (1-t)*a i + t*b i :=
    ((Filter.eventually_all).2 H).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ht' : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  exact (ht.and (ht'.and hm)).exists

/-- Mixing a violating quantum point with a local face point strictly inside
each deletion produces a violation with all deletions local. The hypotheses
describe the finite halfspaces and how the full and deleted behaviors are tested. -/
theorem mix_violating_point {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Finite ι]
    (Q : Set E) (hqconv : Convex ℝ Q) (p q : E) (hp : p ∈ Q) (hq : q ∈ Q)
    (F : E →ᵃ[ℝ] ℝ) (D : ι → E →ᵃ[ℝ] ℝ) (hf0 : F p = 0) (hfq : F q < 0)
    (hd : ∀ i, 0 < D i p) :
    ∃ x ∈ Q, F x < 0 ∧ ∀ i, 0 < D i x := by
  obtain ⟨t,ht,ht1,hh⟩ := common_mixture (fun i => D i p) (fun i => D i q) hd
  let x := (1-t) • p + t • q
  have hs : 1-t+t=1 := by ring
  refine ⟨x,hqconv hp hq (by linarith) ht.le hs, ?_, ?_⟩
  · change F ((1-t) • p + t • q) < 0
    rw [← AffineMap.lineMap_apply_module, F.apply_lineMap, AffineMap.lineMap_apply_module, hf0]
    simpa using mul_neg_of_pos_of_neg ht hfq
  · intro i
    change D i ((1-t) • p + t • q) > 0
    rw [← AffineMap.lineMap_apply_module, (D i).apply_lineMap, AffineMap.lineMap_apply_module]
    exact hh i

end BellCutoff
