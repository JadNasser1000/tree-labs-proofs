module
public import Global.Exhaustion
public import Spriet.CompactOpenEquality
@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Classical Topology ComplexConjugate
namespace Spriet.Compact12
open Global
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]


omit [T2Space G] [SecondCountableTopology G] in
theorem packet_eigen (H : OpenWindows G) (s : G) (ζ : G →ₜ* Circle)
    (hs : s ∈ H.1) (hz : ζ ∈ dualWindow H.1) (a : G) (β : G →ₜ* Circle) :
    let v := windowHaarPacket m H.1 H.2.1 H.2.2 a β
    weyl m s ζ v = ((ζ a * (β s)⁻¹ : Circle) : ℂ) • v := by
  intro v
  have he := windowHaarPacket_ae m H.1 H.2.1 H.2.2 a β
  apply Lp.ext
  filter_upwards [weyl_ae m s ζ v,he,(measurePreserving_mul_left m s⁻¹).quasiMeasurePreserving.ae he,
    Lp.coeFn_smul ((ζ a * (β s)⁻¹ : Circle) : ℂ) v] with x hw hx ht hm
  change v x = _ at hx
  change v (s⁻¹*x) = _ at ht
  change weyl m s ζ v x = _
  rw [hw,ht,hm]
  change _ = _ * v x
  rw [hx]
  have mem : a⁻¹*(s⁻¹*x) ∈ H.1 ↔ a⁻¹*x ∈ H.1 := by
    rw [mul_left_comm,H.1.mul_mem_cancel_left (H.1.inv_mem hs)]
  by_cases k : a⁻¹*x ∈ H.1
  · have hz' : ζ (a⁻¹*x) = 1 := hz _ k
    have hc : ζ x = ζ a := by
      simpa using congrArg (fun t : Circle => ζ a * t) hz'
    simp only [rawPacket,mem,k,ite_true,hc,map_mul,map_inv,Circle.coe_mul]
    ring
  · simp [rawPacket,mem,k]

variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

omit [T2Space G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem continuous_underlying : Continuous (hsUnderlying (μ := m) b) := by
  have h : (hsUnderlying (μ := m) b : HSOperators m b → _) =
      fun A => kernelTransform ((kernelIsometry b).symm A) := by
    funext A
    obtain ⟨K,rfl⟩ := (kernelIsometry b).surjective A
    rw [LinearIsometryEquiv.symm_apply_apply,kernelIsometry_underlying]
    rfl
  rw [h]
  exact kernelTransform.continuous.comp (kernelIsometry b).symm.continuous

theorem limiting_weyl_fixes (W : OpenWindows G) (s : G) (ζ : G →ₜ* Circle)
    (hs : ∀ H : OpenWindows G, s ∈ H.1) (hz : ∀ H : OpenWindows G, ζ ∈ dualWindow H.1)
    (A : HSOperators m b) (ha : IsSelfAdjoint (hsUnderlying b A))
    (hq : ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2),
      conj (compactOpenKD m W b A z) = compactOpenKD m W b A z) :
    conjugate (weyl m s ζ).toContinuousLinearMap (hsUnderlying b A) = hsUnderlying b A := by
  let R := (weyl m s ζ).toContinuousLinearMap
  let E := Lp ℂ 2 m
  let C := (ContinuousLinearMap.compL ℂ E E E R).comp
    ((ContinuousLinearMap.compL ℂ E E E).flip R.adjoint)
  let L : HSOperators m b →L[ℂ] (E →L[ℂ] E) := ⟨hsUnderlying b,continuous_underlying m b⟩
  let D := ((C - ContinuousLinearMap.id ℂ _).comp L).restrictScalars ℝ
  have closed := Submodule.topologicalClosure_minimal (s := Submodule.span ℝ (range (haarProjectorFamily m b)))
    (t := D.ker) (Submodule.span_le.mpr (by
      rintro _ ⟨⟨H,a,β⟩,rfl⟩
      let v := windowHaarPacket m H.1 H.2.1 H.2.2 a β
      change R.comp ((kernelOperator (rankKernel v v)).comp R.adjoint) - kernelOperator (rankKernel v v) = 0
      rw [sub_eq_zero,kernelOperator_rankOne,rankOne_comp,ContinuousLinearMap.adjoint_adjoint,comp_rankOne]
      have ev := packet_eigen m H s ζ (hs H) (hz H) a β
      change R v = ((ζ a * (β s)⁻¹ : Circle) : ℂ) • v at ev
      rw [ev]
      apply ContinuousLinearMap.ext
      intro x
      let c := ζ a * (β s)⁻¹
      change inner ℂ ((c : ℂ) • v) x • ((c : ℂ) • v) = inner ℂ v x • v
      rw [inner_smul_left,smul_smul,← Circle.coe_inv_eq_conj]
      rw [mul_right_comm,← Circle.coe_mul,inv_mul_cancel]
      change ((1 : ℂ) * _) • v = _
      rw [one_mul]))
    D.isClosed_ker
  have h := closed (compactOpen_KDReal_mem_realSpan m W b A ha hq)
  exact sub_eq_zero.mp h
end Spriet.Compact12
