module
public import Global.Resolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical ComplexConjugate
namespace Spriet.Global
variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : I → F →ₗᵢ[ℂ] E) (hJ : IsHilbertSum ℂ (fun _ => F) J)
variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  (R : K → E →ₗᵢ[ℂ] E) (χ : I → K →ₜ* Circle)
  (eigen : ∀ h i v, R h (J i v) = (χ i h : ℂ) • J i v)

include hJ eigen in
omit [IsTopologicalGroup K] in
theorem continuous_action (x : E) : Continuous (fun h => R h x) := by
  let p (s : Finset I) := ∑ i ∈ s, blockP J i x
  have h : TendstoUniformly (fun s h => R h (p s)) (fun h => R h x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (block_strong_sum J hJ x) ε hε] with s hs h
    simpa only [LinearIsometry.dist_map,dist_comm x] using hs
  apply h.continuous (Eventually.frequently (Eventually.of_forall ?_))
  intro s
  simp only [p,map_sum,blockP,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,eigen]
  exact continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp (χ i).continuous).smul continuous_const

def conjugate (S A : E →L[ℂ] E) := S.comp (A.comp S.adjoint)

include hJ eigen in
omit [IsTopologicalGroup K] in
theorem continuous_conjugate (A : E →L[ℂ] E) (hn : (Eq12.nuclearCosts A).Nonempty) :
    Continuous (fun h => conjugate (R h).toContinuousLinearMap A) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  obtain ⟨ht,hc⟩ := Eq12.nuclear_conjugation_tendsto (l := 𝓝 k) (fun h => (R h).toContinuousLinearMap)
    (R k).toContinuousLinearMap A (fun h y => ((R h).norm_map y).le) (fun y => ((R k).norm_map y).le)
    (fun y => (continuous_action J hJ R χ eigen y).continuousAt) hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt tendsto_const_nhds hε] with h hh
  rw [dist_comm,dist_eq_norm]
  exact (Eq12.opNorm_le_nuclearNorm (hc h)).trans_lt hh

omit [CompleteSpace F] [IsTopologicalGroup K] in
include eigen in
theorem adjoint_eigen (h : K) (i : I) (v : F) :
    (R h).toContinuousLinearMap.adjoint (J i v) = (((χ i h)⁻¹ : Circle) : ℂ) • J i v := by
  have he : R h ((((χ i h)⁻¹ : Circle) : ℂ) • J i v) = J i v := by
    rw [map_smul,eigen,smul_smul,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_smul]
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,← (R h).inner_map_map y ((((χ i h)⁻¹ : Circle) : ℂ) • J i v),he]
  rfl

def coefficient (x y : E) : (E →L[ℂ] E) →L[ℂ] ℂ :=
  (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ E y)

omit [CompleteSpace F] [IsTopologicalGroup K] in
include eigen in
theorem conjugate_entry (h : K) (A : E →L[ℂ] E) (i j : I) (v w : F) :
    coefficient (J i v) (J j w) (conjugate (R h).toContinuousLinearMap A) =
      (((χ i h * (χ j h)⁻¹ : Circle) : ℂ)) * coefficient (J i v) (J j w) A := by
  change inner ℂ (J i v) ((R h).toContinuousLinearMap (A ((R h).toContinuousLinearMap.adjoint (J j w)))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left,adjoint_eigen J R χ eigen,adjoint_eigen J R χ eigen,map_smul,
    inner_smul_left,inner_smul_right,← Circle.coe_inv_eq_conj,inv_inv,Circle.coe_mul,mul_assoc]
  rfl

variable [MeasurableSpace K] [BorelSpace K] [CompactSpace K] (μ : Measure K)
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

def haarAverage (A : E →L[ℂ] E) := ∫ h, conjugate (R h).toContinuousLinearMap A ∂μ

include hJ eigen in
theorem average_entry (inj : Function.Injective χ) (A : E →L[ℂ] E) (hn : (Eq12.nuclearCosts A).Nonempty)
    (i j : I) (v w : F) :
    coefficient (J i v) (J j w) (haarAverage R μ A) = if i = j then coefficient (J i v) (J j w) A else 0 := by
  have hi : Integrable (fun h => conjugate (R h).toContinuousLinearMap A) μ :=
    (continuous_conjugate J hJ R χ eigen A hn).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold haarAverage
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  simp_rw [conjugate_entry J R χ eigen]
  let θ := (χ i).toMonoidHom * (χ j).toMonoidHom⁻¹
  change (∫ h, (θ h : ℂ) * _ ∂μ) = _
  rw [integral_mul_const]
  have ht := subgroup_character_integral μ (⊤ : Subgroup K) MeasurableSet.univ θ
  simp only [Subgroup.coe_top,Set.indicator_univ,Subgroup.mem_top,forall_const] at ht
  rw [ht]
  by_cases h : i = j
  · subst j
    simp [θ]
  · have hh : ¬∀ k, θ k = 1 := by
      intro hh
      exact h (inj (DFunLike.ext _ _ fun k => mul_inv_eq_one.mp (hh k)))
    simp [hh,h]

end Spriet.Global
