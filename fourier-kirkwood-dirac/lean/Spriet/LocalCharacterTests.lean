module
public import Spriet.CompactCharacters
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
open MeasureTheory Set Submodule
open scoped ComplexConjugate Classical ENNReal
namespace Spriet
variable {X I : Type*} [TopologicalSpace X] [CommGroup I]
/-- A circle-valued continuous function, regarded as a complex function. -/
def circleFunction (f : C(X, Circle)) : C(X, ℂ) :=
  ⟨fun x => f x, continuous_subtype_val.comp f.continuous⟩

variable (T : I →* C(X, Circle))

def localCharAlgebra : StarSubalgebra ℂ C(X, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (fun i => circleFunction (T i)))
  star_mem' := by
    change Algebra.adjoin ℂ _ ≤ star (Algebra.adjoin ℂ (range (fun i => circleFunction (T i))))
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    apply Algebra.subset_adjoin
    refine ⟨i⁻¹, ?_⟩
    change circleFunction (T i⁻¹) = _
    rw [map_inv]
    ext x
    exact Circle.coe_inv_eq_conj _

theorem localCharAlgebra_span :
    (localCharAlgebra T).toSubalgebra.toSubmodule = span ℂ (range fun i => circleFunction (T i)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨1, ?_⟩ ?_ hx
  · change circleFunction (T 1) = _
    rw [map_one]; rfl
  rintro _ _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ⟨i*j, by change circleFunction (T (i*j)) = _; rw [map_mul]; rfl⟩

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable (k : Measure X) [IsFiniteMeasure k] [k.WeaklyRegular]

theorem local_character_density (sep : ∀ x y : X, x ≠ y → ∃ i, T i x ≠ T i y) :
    (span ℂ (range fun i => ContinuousMap.toLp 2 k ℂ (circleFunction (T i)))).topologicalClosure = ⊤ := by
  have hs : (localCharAlgebra T).SeparatesPoints := by
    intro x y h
    obtain ⟨i,hi⟩ := sep x y h
    exact ⟨_, ⟨_, Algebra.subset_adjoin ⟨i,rfl⟩, rfl⟩, fun he => hi (Subtype.ext he)⟩
  have hd := congrArg (fun A : StarSubalgebra ℂ C(X, ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs)
  change (localCharAlgebra T).toSubalgebra.toSubmodule.topologicalClosure = ⊤ at hd
  rw [localCharAlgebra_span] at hd
  convert! (ContinuousMap.toLp_denseRange ℂ k ℂ (by simp : (2 : ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule hd
  rw [map_span, range_comp']
  rfl

/-- Local Fourier moments determine a square integrable function on a compact slice. -/
theorem local_character_unique (sep : ∀ x y : X, x ≠ y → ∃ i, T i x ≠ T i y)
    {f : X → ℂ} (hf : MemLp f 2 k)
    (hv : ∀ i, ∫ x, f x * conj (T i x : ℂ) ∂k = 0) : f =ᵐ[k] 0 := by
  let v := hf.toLp f
  let S := range fun i => ContinuousMap.toLp 2 k ℂ (circleFunction (T i))
  have hz : v ∈ (span ℂ S)ᗮ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      rw [MeasureTheory.L2.inner_def, ← hv i]
      apply integral_congr_ae
      filter_upwards [((circleFunction (T i)).coeFn_toLp (p := 2) (𝕜 := ℂ) k), hf.coeFn_toLp] with x hx hy
      change _ * _ = _
      rw [show v x = f x from hy, hx]
      rfl
  have htop : (span ℂ S).topologicalClosure = ⊤ := local_character_density T k sep
  rw [← Submodule.orthogonal_closure, htop, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at hz
  apply hf.coeFn_toLp.symm.trans
  change (v : X → ℂ) =ᵐ[k] 0
  rw [hz]
  exact Lp.coeFn_zero ℂ 2 k
end Spriet
