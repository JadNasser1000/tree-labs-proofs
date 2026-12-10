module
public import Global.Translated
public import Global.States

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical
namespace Spriet.Global
universe u
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G)) (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
variable {N : Type*} [Countable N] (b : HilbertBasis N ℂ (Lp ℂ 2 m))

def kdPositive (A : HSOperators m b) : Prop :=
  ∀ᵐ z ∂m.prod (windowDualMeasure m V vc vo), let D := windowOperatorKD m V vc vo sep b A
    0 ≤ (D z).re ∧ (D z).im = 0

theorem symbol_pair (p q : Lp ℂ 2 m) (A : HSOperators m b) :
    let D := windowOperatorKD m V vc vo sep b
    inner ℂ (D (kernelToHS b (rankKernel p q))) (D A) = inner ℂ p (hsUnderlying b A q) := by
  intro D
  obtain ⟨K,rfl⟩ := (kernelIsometry b).surjective A
  let F := windowKernelKD m V vc vo sep b
  change inner ℂ (F ((kernelIsometry b).symm (kernelIsometry b (rankKernel p q)))) (F ((kernelIsometry b).symm (kernelIsometry b K))) = _
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,F.inner_map_map,Eq12.kernel_probe,kernelIsometry_underlying]

def displacedInput (a : G) (β : G →ₜ* Circle) (A : HSOperators m b) :=
  let D := windowOperatorKD m V vc vo sep b
  D.symm (shiftKD m V vc vo a β (D A))

theorem displaced_underlying (a : G) (β : G →ₜ* Circle) (A : HSOperators m b) :
    let W := (weyl m a β).toContinuousLinearMap
    hsUnderlying b (displacedInput m V vc vo sep b a β A) = W.adjoint.comp ((hsUnderlying b A).comp W) := by
  intro W
  let D := windowOperatorKD m V vc vo sep b
  let S := shiftKD m V vc vo a β
  apply ContinuousLinearMap.ext
  intro q
  apply ext_inner_left ℂ
  intro p
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.comp_apply,
    ← symbol_pair m V vc vo sep b p q,← symbol_pair m V vc vo sep b (W p) (W q)]
  change inner ℂ (D (kernelToHS b (rankKernel p q))) (D (D.symm (S (D A)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,← translated_rank_symbol m V vc vo sep b a β p q,S.inner_map_map]
  rfl

theorem displaced_positive (a : G) (β : G →ₜ* Circle) (A : HSOperators m b)
    (h : kdPositive m V vc vo sep b A) : kdPositive m V vc vo sep b (displacedInput m V vc vo sep b a β A) := by
  let n := windowDualMeasure m V vc vo
  let D := windowOperatorKD m V vc vo sep b
  let : n.IsHaarMeasure := windowDualMeasure_haar m V vc vo
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let hp := (measurePreserving_mul_left m a).prod (measurePreserving_mul_left n β)
  change ∀ᵐ z ∂m.prod n, 0 ≤ (D (D.symm (shiftKD m V vc vo a β (D A))) z).re ∧ (D (D.symm (shiftKD m V vc vo a β (D A))) z).im = 0
  simp only [LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [hp.quasiMeasurePreserving.ae h,shiftKD_ae m V vc vo a β (D A)] with z hz he
  rw [he]
  exact hz

theorem pure_displace (a : G) (β : G →ₜ* Circle) (v : Lp ℂ 2 m)
    (h : kdPositive m V vc vo sep b (kernelToHS b (rankKernel v v))) :
    kdPositive m V vc vo sep b (kernelToHS b (rankKernel (weyl m a β v) (weyl m a β v))) := by
  let n := windowDualMeasure m V vc vo
  let D := windowOperatorKD m V vc vo sep b
  let B := D (kernelToHS b (rankKernel (weyl m a β v) (weyl m a β v)))
  let : n.IsHaarMeasure := windowDualMeasure_haar m V vc vo
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  have he : shiftKD m V vc vo a β B = _ := translated_rank_symbol m V vc vo sep b a β v v
  have hx := shiftKD_ae m V vc vo a β B
  rw [he] at hx
  have hy : ∀ᵐ z ∂m.prod n, 0 ≤ (B (a*z.1,β*z.2)).re ∧ (B (a*z.1,β*z.2)).im = 0 := by
    filter_upwards [h,hx] with z h1 h2
    rw [← h2]
    exact h1
  let inv := (measurePreserving_mul_left m a⁻¹).prod (measurePreserving_mul_left n β⁻¹)
  filter_upwards [inv.quasiMeasurePreserving.ae hy] with z hz
  simpa only [Prod.map_fst,Prod.map_snd,mul_inv_cancel_left] using hz

variable [Fintype (Eq12.Block U V)]
theorem translated_corner_cone (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
    IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H)
    (hUV : U ≤ V) (A : HSOperators m b) (ha : (hsUnderlying b A).IsPositive)
    (hA : kdPositive m V vc vo sep b A) (i : sectors U V) :
    ∃ (I : Type u) (_ : Fintype I) (w : I → ℝ) (v : I → Lp ℂ 2 m),
      (∀ k, 0 ≤ w k) ∧ (∀ k, ‖v k‖ = 1) ∧
      (∀ k, kdPositive m V vc vo sep b (kernelToHS b (rankKernel (v k) (v k)))) ∧
      corner (sectorLift m U V uc uo hUV) (hsUnderlying b A) i = ∑ k, w k • rankOne ℂ (v k) (v k) := by
  let W := (weyl m i.1.out i.2.out).toContinuousLinearMap
  let C := displacedInput m V vc vo sep b i.1.out i.2.out A
  have he := displaced_underlying m V vc vo sep b i.1.out i.2.out A
  have hc : (hsUnderlying b C).IsPositive := he ▸ ha.adjoint_conj W
  obtain ⟨I,hI,w,v,hw,hv,hp,h⟩ := Eq12.lifted_corner_cone m U V uc uo vc vo sep b chain hUV C hc
    (displaced_positive m V vc vo sep b i.1.out i.2.out A hA)
  let J := (Eq12.lift m U V uc uo hUV).toContinuousLinearMap
  let P := J.comp J.adjoint
  change P.comp ((hsUnderlying b C).comp P) = _ at h
  refine ⟨I,hI,w,fun k => W (v k),hw,fun k => ((weyl m i.1.out i.2.out).norm_map _).trans (hv k),
    fun k => pure_displace m V vc vo sep b i.1.out i.2.out _ (hp k),?_⟩
  let L := (ContinuousLinearMap.compL ℂ _ _ _ W).comp ((ContinuousLinearMap.compL ℂ _ _ _).flip W.adjoint)
  have hh := congrArg L h
  rw [map_sum] at hh
  change W.comp ((P.comp ((hsUnderlying b C).comp P)).comp W.adjoint) = _ at hh
  have hR (k : I) : L (w k • rankOne ℂ (v k) (v k)) = w k • rankOne ℂ (W (v k)) (W (v k)) := by
    change L ((w k : ℂ) • rankOne ℂ (v k) (v k)) = _
    rw [map_smul]
    change (w k : ℂ) • W.comp ((rankOne ℂ _ _).comp W.adjoint) = _
    rw [rankOne_comp,ContinuousLinearMap.adjoint_adjoint,comp_rankOne]
    rfl
  simp_rw [hR] at hh
  rw [show hsUnderlying b C = _ from he] at hh
  let Q := (W.comp J).comp (W.comp J).adjoint
  change Q.comp ((hsUnderlying b A).comp Q.adjoint) = _
  simpa only [Q,P,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_assoc] using hh

end Spriet.Global
