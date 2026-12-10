module
public import Global.Pinching

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical ComplexConjugate
namespace Spriet.Global
variable {I E F M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : I → F →ₗᵢ[ℂ] E) (hJ : IsHilbertSum ℂ (fun _ => F) J)
  (u : M → E) (hs : Summable fun n => ‖u n‖^2) (A : E →L[ℂ] E)
  (ha : HasSum (fun n => rankOne ℂ (u n) (u n)) A)

include hJ hs ha in
theorem finite_tail [Countable I] [Countable M] (s : Finset I) :
    (∑' i : {i // i ∉ s}, atomMass J u i) ∈
      Eq12.nuclearCosts (diagonalAtoms J u - ∑ i ∈ s, corner J A i) := by
  let e : {i // i ∉ s} × M → I × M := fun p => (p.1.val,p.2)
  have he : Function.Injective e := fun p q h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  let v := fun p : {i // i ∉ s} × M => blockP J p.1.val (u p.2)
  have hm : Summable fun p => ‖v p‖^2 := (joint_mass J hJ u hs).summable.comp_injective (i := e) he
  have hr : Summable fun p => rankOne ℂ (v p) (v p) := (joint_summable J hJ u hs).comp_injective (i := e) he
  have ht := hr.hasSum.prod_fiberwise (g := fun i : {i // i ∉ s} => corner J A i.val)
    (fun i => conjugate_series u ha (blockP J i.val))
  have hcs := corner_series J hJ u hs A ha
  have heq := hcs.summable.sum_add_tsum_compl (s := s)
  rw [hcs.tsum_eq] at heq
  change _ + (∑' i : {i // i ∉ s}, corner J A i.val) = _ at heq
  rw [ht.tsum_eq] at heq
  have hval : (∑' p, rankOne ℂ (v p) (v p)) = diagonalAtoms J u - ∑ i ∈ s, corner J A i := by
    rw [← heq,add_sub_cancel_left]
  have hh := hr.hasSum
  rw [hval] at hh
  have hcost := positive_cost v hm hh
  rw [hm.tsum_prod' (fun i => hm.prod_factor i)] at hcost
  exact hcost

include hJ hs ha in
theorem nuclear_finite_convergence [Countable I] [Countable M] :
    Tendsto (fun s : Finset I => Eq12.nuclearNorm (diagonalAtoms J u - ∑ i ∈ s, corner J A i)) atTop (𝓝 0) := by
  have hm := sector_masses J hJ u hs
  have ht : Tendsto (fun s : Finset I => (∑' n, ‖u n‖^2) - ∑ i ∈ s, atomMass J u i) atTop (𝓝 0) := by
    exact sub_self (∑' n, ‖u n‖^2) ▸ (tendsto_const_nhds (x := ∑' n, ‖u n‖^2)).sub hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun _ => Real.sInf_nonneg (Eq12.nuclear_costs_nonneg _)
  · intro s
    have h := hm.summable.sum_add_tsum_compl (s := s)
    rw [hm.tsum_eq] at h
    dsimp only
    rw [← h,add_sub_cancel_left]
    exact csInf_le ⟨0,Eq12.nuclear_costs_nonneg _⟩ (finite_tail J hJ u hs A ha s)

def diagonalTrace {B : Type*} (b : HilbertBasis B ℂ E) (T : E →L[ℂ] E) :=
  ∑' k, (inner ℂ (b k) (T (b k))).re

omit [CompleteSpace E] in
theorem rankOne_diagonal (v x : E) :
    (inner ℂ x (rankOne ℂ v v x)).re = ‖inner ℂ v x‖^2 := by
  rw [rankOne_apply,inner_smul_right,← inner_conj_symm x v,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

include hs ha in
omit [CompleteSpace E] in
theorem trace_series {B : Type*} (b : HilbertBasis B ℂ E) :
    HasSum (fun k => (inner ℂ (b k) (A (b k))).re) (∑' n, ‖u n‖^2) := by
  let f := fun p : M × B => ‖inner ℂ (u p.1) (b p.2)‖^2
  have e (n : M) : HasSum (fun k => f (n,k)) (‖u n‖^2) := hilbertBasis_column_parseval b (u n)
  have h : Summable f := (summable_prod_of_nonneg (f := f) fun _ => sq_nonneg _).mpr
    ⟨fun n => (e n).summable,by simpa only [(e _).tsum_eq] using hs⟩
  have ht := h.hasSum
  rw [h.tsum_prod' (fun n => (e n).summable)] at ht
  simp only [(e _).tsum_eq] at ht
  have h' := (Equiv.prodComm B M).hasSum_iff.mpr ht
  apply h'.prod_fiberwise
  intro k
  let L := Complex.reCLM.comp ((coefficient (b k) (b k)).restrictScalars ℝ)
  have hL := ha.map L L.continuous
  change HasSum (fun n => (inner ℂ (b k) (rankOne ℂ (u n) (u n) (b k))).re) _ at hL
  change HasSum (fun n => ‖inner ℂ (u n) (b k)‖^2) _
  simp only [rankOne_diagonal] at hL
  exact hL

include hJ hs ha in
theorem trace_conservation {B : Type*} (b : HilbertBasis B ℂ E) :
    diagonalTrace b (diagonalAtoms J u) = diagonalTrace b A := by
  have h := trace_series (fun p : I × M => blockP J p.1 (u p.2)) (joint_mass J hJ u hs).summable
    (diagonalAtoms J u) (joint_summable J hJ u hs).hasSum b
  exact h.tsum_eq.trans ((joint_mass J hJ u hs).tsum_eq.trans (trace_series u hs A ha b).tsum_eq.symm)

include hJ hs ha in
theorem block_trace {B : Type*} (b : HilbertBasis B ℂ E) (i : I) :
    diagonalTrace b (corner J A i) = atomMass J u i :=
  (trace_series (fun n => blockP J i (u n)) ((joint_mass J hJ u hs).summable.prod_factor i)
    (corner J A i) (conjugate_series u ha (blockP J i)) b).tsum_eq

end Spriet.Global
