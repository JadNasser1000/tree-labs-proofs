module
public import Global.HaarAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical ComplexConjugate
namespace Spriet.Global
variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : I → F →ₗᵢ[ℂ] E) (hJ : IsHilbertSum ℂ (fun _ => F) J)

include hJ in
theorem block_on_sector (i j : I) (v : F) : blockP J i (J j v) = if i = j then J j v else 0 := by
  by_cases h : i = j
  · subst j
    simp only [ite_true,blockP,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap]
    congr 1
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (J i).inner_map_map w v
  · simp only [h,ite_false,blockP,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap]
    rw [← (J i).map_zero]
    congr 1
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,inner_zero_right]
    exact hJ.OrthogonalFamily h w v

include hJ in
theorem sector_ext {x y : E} (eq : ∀ i v, inner ℂ (J i v) x = inner ℂ (J i v) y) : x = y := by
  apply hJ.linearIsometryEquiv.injective
  apply Subtype.ext
  funext i
  rw [← block_coord J hJ,← block_coord J hJ]
  apply ext_inner_left ℂ
  intro v
  simpa only [ContinuousLinearMap.adjoint_inner_right,LinearIsometry.coe_toContinuousLinearMap] using eq i v

include hJ in
theorem operator_ext {A B : E →L[ℂ] E}
    (eq : ∀ i j v w, coefficient (J i v) (J j w) A = coefficient (J i v) (J j w) B) : A = B := by
  have e (j : I) (w : F) : A (J j w) = B (J j w) := sector_ext J hJ (fun i v => eq i j v w)
  ext x
  apply HasSum.unique ((block_strong_sum J hJ x).map A A.continuous)
  convert (block_strong_sum J hJ x).map B B.continuous using 1
  funext i
  exact e i _

def corner (A : E →L[ℂ] E) (i : I) := conjugate (blockP J i) A

include hJ in
theorem corner_entry (A : E →L[ℂ] E) (i j k : I) (v w : F) :
    coefficient (J i v) (J j w) (corner J A k) =
    if k = i ∧ k = j then coefficient (J i v) (J j w) A else 0 := by
  change inner ℂ (J i v) (blockP J k (A ((blockP J k).adjoint (J j w)))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left,block_selfAdjoint,block_on_sector J hJ,block_on_sector J hJ]
  split_ifs <;> simp_all [coefficient]
  grind

variable {M : Type*} (u : M → E)
def atomMass (i : I) := ∑' n, ‖blockP J i (u n)‖^2

include hJ in
theorem joint_mass (hs : Summable fun n => ‖u n‖^2) :
    HasSum (fun p : I × M => ‖blockP J p.1 (u p.2)‖^2) (∑' n, ‖u n‖^2) := by
  let f := fun p : M × I => ‖blockP J p.2 (u p.1)‖^2
  have e (n : M) : HasSum (fun i => f (n,i)) (‖u n‖^2) := block_energy J hJ (u n)
  have h : Summable f := (summable_prod_of_nonneg (f := f) (fun p => sq_nonneg _)).mpr
    ⟨fun n => (e n).summable,by simpa only [(e _).tsum_eq] using hs⟩
  have t := h.hasSum
  rw [h.tsum_prod' (fun n => (e n).summable)] at t
  simp only [(e _).tsum_eq] at t
  exact (Equiv.prodComm I M).hasSum_iff.mpr t

include hJ in
theorem sector_masses (hs : Summable fun n => ‖u n‖^2) :
    HasSum (atomMass J u) (∑' n, ‖u n‖^2) :=
  (joint_mass J hJ u hs).prod_fiberwise fun i => ((joint_mass J hJ u hs).summable.prod_factor i).hasSum

def diagonalAtoms := ∑' p : I × M, rankOne ℂ (blockP J p.1 (u p.2)) (blockP J p.1 (u p.2))

include hJ in
theorem joint_summable (hs : Summable fun n => ‖u n‖^2) :
    Summable fun p : I × M => rankOne ℂ (blockP J p.1 (u p.2)) (blockP J p.1 (u p.2)) := by
  apply (joint_mass J hJ u hs).summable.of_norm_bounded
  intro p
  simp [pow_two]

theorem conjugate_series {A : E →L[ℂ] E} (ha : HasSum (fun n => rankOne ℂ (u n) (u n)) A) (S : E →L[ℂ] E) :
    HasSum (fun n => rankOne ℂ (S (u n)) (S (u n))) (conjugate S A) := by
  let L := (ContinuousLinearMap.compL ℂ E E E S).comp ((ContinuousLinearMap.compL ℂ E E E).flip S.adjoint)
  have h := ha.map L L.continuous
  change HasSum (fun n => S.comp ((rankOne ℂ (u n) (u n)).comp S.adjoint)) (conjugate S A) at h
  simpa only [rankOne_comp,ContinuousLinearMap.adjoint_adjoint,comp_rankOne] using h

include hJ in
theorem corner_series (hs : Summable fun n => ‖u n‖^2) (A : E →L[ℂ] E)
    (ha : HasSum (fun n => rankOne ℂ (u n) (u n)) A) :
    HasSum (corner J A) (diagonalAtoms J u) :=
  (joint_summable J hJ u hs).hasSum.prod_fiberwise (fun i => conjugate_series u ha (blockP J i))

omit [CompleteSpace E] in
theorem positive_cost {M : Type*} [Countable M] (v : M → E) {A : E →L[ℂ] E}
    (hs : Summable fun n => ‖v n‖^2) (ha : HasSum (fun n => rankOne ℂ (v n) (v n)) A) :
    (∑' n, ‖v n‖^2) ∈ Eq12.nuclearCosts A := by
  let e := (equivShrink.{0} M).symm
  let : Countable (Shrink.{0} M) := e.injective.countable
  refine ⟨Shrink M,inferInstance,v ∘ e,v ∘ e,?_,e.hasSum_iff.mpr ha,?_⟩
  · simp only [Function.comp_apply,← sq]
    exact e.summable_iff.mpr hs
  · simpa only [Function.comp_apply,← sq] using (e.tsum_eq (fun n => ‖v n‖^2)).symm

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] (R : K → E →ₗᵢ[ℂ] E)
  (χ : I → K →ₜ* Circle) (eigen : ∀ h i v, R h (J i v) = (χ i h : ℂ) • J i v)
  (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

include hJ eigen in
theorem exact_pinching [Countable M] (inj : Function.Injective χ) (hs : Summable fun n => ‖u n‖^2)
    (A : E →L[ℂ] E) (ha : HasSum (fun n => rankOne ℂ (u n) (u n)) A) :
    haarAverage R μ A = diagonalAtoms J u := by
  apply operator_ext J hJ
  intro i j v w
  rw [average_entry J hJ R χ eigen μ inj A ⟨_,positive_cost u hs ha⟩]
  let L := coefficient (J i v) (J j w)
  have h := (corner_series J hJ u hs A ha).map L L.continuous
  change HasSum (fun k => coefficient (J i v) (J j w) (corner J A k)) _ at h
  simp_rw [corner_entry J hJ] at h
  by_cases hij : i = j
  · subst j
    simp only [and_self] at h
    simp only [ite_true]
    exact (hasSum_ite_eq i _).unique h
  · have hf (k : I) : ¬(k = i ∧ k = j) := fun ⟨hi,hj⟩ => hij (hi.symm.trans hj)
    simp only [hf,ite_false] at h
    simpa [hij] using (hasSum_zero.unique h)

end Spriet.Global
