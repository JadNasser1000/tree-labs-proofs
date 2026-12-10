module
public import Global.Trace
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical ComplexConjugate
namespace Spriet.Global
variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (b : HilbertBasis B ℂ E) (A : E →L[ℂ] E)

/-- Positive square-root columns give the actual positive nuclear expansion. -/
theorem sqrt_columns (ha : A.IsPositive)
    (ht : HasSum (fun k => (inner ℂ (b k) (A (b k))).re) 1) :
    HasSum (fun k => ‖CFC.sqrt A (b k)‖^2) 1 ∧
    HasSum (fun k => rankOne ℂ (CFC.sqrt A (b k)) (CFC.sqrt A (b k))) A := by
  let S := CFC.sqrt A
  have hsa : S.adjoint = S := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint.star_eq
  have hs (x : E) : S (S x) = A x := DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self A (ContinuousLinearMap.nonneg_iff_isPositive.mpr ha)) x
  have hd (x : E) : ‖S x‖^2 = (inner ℂ x (A x)).re := by
    rw [← hs,← hsa,ContinuousLinearMap.adjoint_inner_right,hsa]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (S x)).symm
  have hc : HasSum (fun k => ‖S (b k)‖^2) 1 := by simpa only [hd] using ht
  have hr : Summable (fun k => rankOne ℂ (S (b k)) (S (b k))) := hc.summable.of_norm_bounded (by simp [pow_two])
  refine ⟨hc,?_⟩
  convert hr.hasSum using 1
  ext x
  have l := hr.hasSum.mapL (ContinuousLinearMap.apply ℂ E x)
  have r := (b.hasSum_repr (S x)).mapL S
  change HasSum (fun k => rankOne ℂ (S (b k)) (S (b k)) x) _ at l
  simp only [rankOne_apply,← ContinuousLinearMap.adjoint_inner_right,hsa] at l
  simp only [HilbertBasis.repr_apply_apply,map_smul,hs] at r
  exact r.unique l

theorem positive_expansion (ha : A.IsPositive)
    (ht : HasSum (fun k => (inner ℂ (b k) (A (b k))).re) 1) :
    ∃ u : B → E, HasSum (fun k => ‖u k‖^2) 1 ∧ HasSum (fun k => rankOne ℂ (u k) (u k)) A :=
  ⟨_,sqrt_columns b A ha ht⟩

omit [CompleteSpace E] in
theorem positive_of_series {M : Type*} {v : M → E}
    (ha : HasSum (fun n => rankOne ℂ (v n) (v n)) A) : A.IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  let T := coefficient x x
  have hc := ha.mapL T
  have he (n : M) : T (rankOne ℂ (v n) (v n)) = (‖inner ℂ (v n) x‖^2 : ℝ) := by
    change inner ℂ x (rankOne ℂ (v n) (v n) x) = _
    rw [rankOne_apply,inner_smul_right,← inner_conj_symm x (v n),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change HasSum (fun n => T (rankOne ℂ (v n) (v n))) (T A) at hc
  simp_rw [he] at hc
  have hr := hc.mapL Complex.reCLM
  change HasSum (fun n => ((↑(‖inner ℂ (v n) x‖^2) : ℂ)).re) (T A).re at hr
  simp only [Complex.ofReal_re] at hr
  have hv := hr.mapL Complex.ofRealCLM
  have hreal : ((T A).re : ℂ) = T A := hv.unique hc
  have hnn : 0 ≤ (T A).re := ge_of_tendsto' hr (fun s => Finset.sum_nonneg fun n _ => sq_nonneg _)
  have hcj := congrArg (starRingEnd ℂ) hreal
  change conj (↑(inner ℂ x (A x)).re : ℂ) = conj (inner ℂ x (A x)) at hcj
  rw [Complex.conj_ofReal,inner_conj_symm] at hcj
  rw [inner_re_symm (A x)]
  exact ⟨hcj,hnn⟩

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G)) (vo : IsOpen (V : Set G))
  [Fintype (Eq12.Block U V)] (hUV : U ≤ V)
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)

include uc vo in
omit [T2Space G] [Fintype (Eq12.Block U V)] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem sectors_countable : Countable (sectors U V) := by
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology vo
  let : DiscreteTopology ((G →ₜ* Circle) ⧸ dualWindow U) := QuotientGroup.discreteTopology (dualWindow_isOpen U uc)
  let : Countable (G ⧸ V) := countable_of_Lindelof_of_discrete
  let : Countable ((G →ₜ* Circle) ⧸ dualWindow U) := countable_of_Lindelof_of_discrete
  exact inferInstanceAs (Countable ((G ⧸ V) × ((G →ₜ* Circle) ⧸ dualWindow U)))

variable {N : Type*} [Countable N] (b₀ : HilbertBasis N ℂ (Lp ℂ 2 m))

include vo sep in
/-- Fixed-window recovery on the position Hilbert space, for a positive operator of trace one.
The integral is in bounded operators; the unconditional series converges in nuclear norm. -/
theorem weyl_pinching (μ : Measure (acting U V)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (T : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (ha : T.IsPositive)
    (ht : HasSum (fun k => (inner ℂ (b₀ k) (T (b₀ k))).re) 1) :
    let J := sectorLift m U V uc uo hUV
    let P := haarAverage (fun h : acting U V => weyl m h.1 h.2) μ T
    HasSum (corner J T) P ∧
      Tendsto (fun s : Finset (sectors U V) => Eq12.nuclearNorm (P - ∑ i ∈ s, corner J T i)) atTop (𝓝 0) ∧
      P.IsPositive ∧ HasSum (fun k => (inner ℂ (b₀ k) (P (b₀ k))).re) 1 ∧
      HasSum (fun i => diagonalTrace b₀ (corner J T i)) 1 := by
  intro J P
  let : CompactSpace U := isCompact_iff_compactSpace.mp uc
  let : CompactSpace (dualWindow V) := isCompact_iff_compactSpace.mp (dualWindow_isCompact V vo)
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : SecondCountableTopology U := (Topology.IsInducing.subtypeVal (t := (U : Set G))).secondCountableTopology
  let : SecondCountableTopology (dualWindow V) := (Topology.IsInducing.subtypeVal (t := (dualWindow V : Set (G →ₜ* Circle)))).secondCountableTopology
  let : BorelSpace (acting U V) := inferInstanceAs (BorelSpace (U × dualWindow V))
  let : CompactSpace (acting U V) := inferInstanceAs (CompactSpace (U × dualWindow V))
  let : Countable (sectors U V) := sectors_countable U V uc vo
  obtain ⟨u,hs,hA⟩ := positive_expansion b₀ T ha ht
  have hJ := sector_resolution m U V uc uo vo hUV sep
  have he : P = diagonalAtoms J u := exact_pinching J hJ u (fun h : acting U V => weyl m h.1 h.2)
    (weight U V) (fun h i v => sector_eigen m U V uc uo hUV i v h) μ (weight_injective U V vo) hs.summable T hA
  rw [he]
  have mass := joint_mass J hJ u hs.summable
  have series := (joint_summable J hJ u hs.summable).hasSum
  refine ⟨corner_series J hJ u hs.summable T hA,nuclear_finite_convergence J hJ u hs.summable T hA,
    positive_of_series _ series,?_,?_⟩
  · have h := trace_series (fun p : sectors U V × N => blockP J p.1 (u p.2)) mass.summable (diagonalAtoms J u) series b₀
    rw [mass.tsum_eq,hs.tsum_eq] at h
    exact h
  · simp_rw [block_trace J hJ u hs.summable T hA b₀]
    exact hs.tsum_eq ▸ sector_masses J hJ u hs.summable

end Spriet.Global
