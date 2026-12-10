module
public import Spriet.KernelEquivalence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Spriet
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {ι : Type*}

/-- The independently defined Hilbert–Schmidt condition on actual bounded linear operators. -/
def hsColumnSubmodule (μ : Measure X) (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    Submodule ℂ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) where
  carrier := {A | Memℓp (fun i => A (b i)) 2}
  zero_mem' := zero_memℓp
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.const_smul c

/-- A type copy permits the Schatten norm to coexist with the usual operator norm. -/
def HSOperators (μ : Measure X) (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :=
  ↥(hsColumnSubmodule μ b)

instance hsAddCommGroup (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) : AddCommGroup (HSOperators μ b) :=
  inferInstanceAs (AddCommGroup ↥(hsColumnSubmodule μ b))

instance hsModule (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) : Module ℂ (HSOperators μ b) :=
  inferInstanceAs (Module ℂ ↥(hsColumnSubmodule μ b))

/-- Forget the Hilbert–Schmidt condition and retain the bounded operator. -/
def hsUnderlying (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    HSOperators μ b →ₗ[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) := (hsColumnSubmodule μ b).subtype

/-- Actual columns with their square-summable sequence norm. -/
def hsColumns (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    HSOperators μ b →ₗ[ℂ] lp (fun _ : ι => Lp ℂ 2 μ) 2 where
  toFun A := ⟨fun i => hsUnderlying b A (b i),
    (show ↥(hsColumnSubmodule μ b) from A).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hsColumns_injective (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    Function.Injective (hsColumns (μ := μ) b) := by
  intro A B he
  apply Subtype.ext
  apply ContinuousLinearMap.ext_on (s := Set.range b)
  · change ∀ x, x ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure
    simp [b.dense_span]
  rintro _ ⟨i, rfl⟩
  exact congrArg (fun h : lp (fun _ : ι => Lp ℂ 2 μ) 2 => h i) he

instance hsNormedAddCommGroup (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    NormedAddCommGroup (HSOperators μ b) :=
  NormedAddCommGroup.induced _ _ (hsColumns b) (hsColumns_injective b)

instance hsNormedSpace (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) : NormedSpace ℂ (HSOperators μ b) :=
  NormedSpace.induced ℂ _ _ (hsColumns b)

theorem hsNorm_hasSum (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (A : HSOperators μ b) :
    HasSum (fun i => ‖hsUnderlying b A (b i)‖ ^ 2) (‖A‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (hsColumns b A)
  change HasSum (fun i => ‖(hsColumns b A) i‖ ^ 2) (‖hsColumns b A‖ ^ 2)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

variable [SFinite μ] [SFinite ν] [Countable ι]

/-- The operator constructed by integration, equipped with its Hilbert–Schmidt witness. -/
def kernelToHS (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (K : Lp ℂ 2 (μ.prod ν)) : HSOperators μ b :=
  ⟨kernelOperator K, memℓp_gen (by simpa using (kernelOperator_hasSum K b).summable)⟩

/-- The canonical complex-linear isometric equivalence, acting by actual integral operators. -/
def kernelIsometry (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] HSOperators μ b := by
  let L : Lp ℂ 2 (μ.prod ν) →ₗᵢ[ℂ] HSOperators μ b :=
    { toFun := kernelToHS b
      map_add' := fun K L => Subtype.ext (kernelOperator_add K L)
      map_smul' := fun c K => Subtype.ext (kernelOperator_smul c K)
      norm_map' := fun K => by
        change ‖kernelToHS b K‖ = ‖K‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        exact (hsNorm_hasSum b (kernelToHS b K)).unique (kernelOperator_hasSum K b) }
  apply LinearIsometryEquiv.ofSurjective L
  intro A
  obtain ⟨K, _, hK⟩ := kernel_reconstruction b (hsUnderlying b A) (hsNorm_hasSum b A).summable
  exact ⟨K, Subtype.ext hK⟩

theorem kernelIsometry_underlying (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (K : Lp ℂ 2 (μ.prod ν)) :
    hsUnderlying b (kernelIsometry b K) = kernelOperator K := rfl

/-- The column criterion and its numerical value are independent of the countable basis. -/
theorem hs_basis_independent {κ : Type*} [Countable κ]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (c : HilbertBasis κ ℂ (Lp ℂ 2 ν))
    (A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) (r : ℝ) :
    HasSum (fun i => ‖A (b i)‖ ^ 2) r ↔ HasSum (fun j => ‖A (c j)‖ ^ 2) r := by
  constructor
  · intro h
    obtain ⟨K, _, rfl⟩ := kernel_reconstruction b A h.summable
    rw [h.unique (kernelOperator_hasSum K b)]
    exact kernelOperator_hasSum K c
  · intro h
    obtain ⟨K, _, rfl⟩ := kernel_reconstruction c A h.summable
    rw [h.unique (kernelOperator_hasSum K c)]
    exact kernelOperator_hasSum K b

/-- A Hilbert basis of a separable complex Hilbert space has countable index. -/
theorem hilbertBasis_index_countable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace.SeparableSpace E] {κ : Type*} (b : HilbertBasis κ ℂ E) : Countable κ := by
  let B := fun i => Metric.ball (b i) (1/2 : ℝ)
  have dis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h := @norm_sub_sq ℂ _ _ _ _ (b i) (b j)
    rw [b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one, b.orthonormal.inner_eq_zero hij] at h
    simp at h
    nlinarith [norm_nonneg (b i - b j)]
  exact dis.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num))

/-- For second-countable Borel input and s-finite measures the countable basis exists.
In particular every Haar L² space in the two Spriet targets meets the hypothesis. -/
theorem exists_countable_l2_basis [TopologicalSpace Y] [SecondCountableTopology Y] [BorelSpace Y] :
    ∃ w : Set (Lp ℂ 2 ν), Countable w ∧ Nonempty (HilbertBasis w ℂ (Lp ℂ 2 ν)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  exact ⟨w, hilbertBasis_index_countable b, ⟨b⟩⟩

/-- Specialization to every Hausdorff second-countable LCA group with its given Haar
measure. The input basis and square-summability test are obtained from the hypotheses. -/
theorem haar_kernel_representation {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure] :
    ∃ (w : Set (Lp ℂ 2 m)) (b : HilbertBasis w ℂ (Lp ℂ 2 m)), Countable w ∧
      (∀ A : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m, (∃! K : Lp ℂ 2 (m.prod m), kernelOperator K = A) ↔
        Summable (fun i => ‖A (b i)‖ ^ 2)) ∧
      (∀ K : Lp ℂ 2 (m.prod m), HasSum (fun i => ‖kernelOperator K (b i)‖ ^ 2) (‖K‖ ^ 2)) := by
  obtain ⟨w, hc, ⟨b⟩⟩ := exists_countable_l2_basis (ν := m)
  let : Countable w := hc
  exact ⟨w, b, hc, existsUnique_kernel_iff b, fun K => kernelOperator_hasSum K b⟩

end Spriet
