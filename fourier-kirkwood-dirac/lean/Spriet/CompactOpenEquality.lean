module
public import Spriet.CompactOpenRealSpan
public import Spriet.CommonHaarKD
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Submodule
open scoped ComplexConjugate Classical
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (W : OpenWindows G)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

/-- All pure normalized states with nonnegative position/Fourier KD symbol. -/
def compactOpenPurePositive : Set (HSOperators m b) :=
  {A | ∃ v : Lp ℂ 2 m, ‖v‖ = 1 ∧ A = kernelToHS b (rankKernel v v) ∧
    ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2), ∃ r : ℝ, 0 ≤ r ∧ compactOpenKD m W b A z = (r : ℂ)}

theorem haarProjectorFamily_purePositive (i : OpenWindows G × (G × (G →ₜ* Circle))) :
    haarProjectorFamily m b i ∈ compactOpenPurePositive m W b := by
  rcases i with ⟨U,a,η⟩
  let v := windowHaarPacket m U.1 U.2.1 U.2.2 a η
  refine ⟨v,windowHaarPacket_unit m U.1 U.2.1 U.2.2 a η,rfl,?_⟩
  filter_upwards [compactOpen_packet_symbol m W b U.1 U.2.1 U.2.2 a η] with z hz
  change compactOpenKD m W b (kernelToHS b (rankKernel v v)) z = _ at hz
  change ∃ r : ℝ, 0 ≤ r ∧ compactOpenKD m W b (kernelToHS b (rankKernel v v)) z = (r : ℂ)
  rw [hz]
  split_ifs
  · exact ⟨1,zero_le_one,by simp⟩
  · exact ⟨0,le_rfl,by simp⟩

/-- The closed real subspace cut out by adjoint symmetry and KD reality. -/
def compactOpenRealSpace : Submodule ℝ (HSOperators m b) :=
  let B := (kernelIsometry b).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let Q := (compactOpenKD m W b).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let n := m.prod (windowDualMeasure m W.1 W.2.1 W.2.2)
  ((kernelAdjoint m - ContinuousLinearMap.id ℝ _).comp B).ker ⊓
    ((conjugateLp n - ContinuousLinearMap.id ℝ _).comp Q).ker

theorem compactOpenRealSpace_closed : IsClosed (compactOpenRealSpace m W b : Set (HSOperators m b)) :=
  (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)

theorem compactOpenRealSpace_mem (A : HSOperators m b) :
    A ∈ compactOpenRealSpace m W b ↔ IsSelfAdjoint (hsUnderlying b A) ∧
      ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2), conj (compactOpenKD m W b A z) = compactOpenKD m W b A z := by
  let K := (kernelIsometry b).symm A
  let q := compactOpenKD m W b A
  let p := m.prod (windowDualMeasure m W.1 W.2.1 W.2.2)
  change (kernelAdjoint m K - K = 0 ∧ conjugateLp p q - q = 0) ↔ _
  rw [sub_eq_zero,sub_eq_zero,selfAdjoint_iff_kernel]
  apply and_congr
  · constructor
    · intro h
      filter_upwards [kernelAdjoint_ae m K] with z hz
      rw [h] at hz
      exact (Complex.conj_conj _).symm.trans (congrArg (starRingEnd ℂ) hz).symm
    · intro h
      apply Lp.ext
      filter_upwards [kernelAdjoint_ae m K,h] with z h₁ h₂
      exact h₁.trans ((congrArg (starRingEnd ℂ) h₂).trans (Complex.conj_conj _))
  · constructor
    · intro h
      have hh := conjugateLp_ae p q
      rw [h] at hh
      exact hh.symm
    · intro h
      exact Lp.ext ((conjugateLp_ae p q).trans h)

theorem purePositive_mem_compactOpenRealSpace {A : HSOperators m b} (h : A ∈ compactOpenPurePositive m W b) :
    A ∈ compactOpenRealSpace m W b := by
  obtain ⟨v,_,rfl,hq⟩ := h
  apply (compactOpenRealSpace_mem m W b _).mpr
  constructor
  · change star (kernelOperator (rankKernel v v)) = kernelOperator (rankKernel v v)
    rw [kernelOperator_rankOne,ContinuousLinearMap.star_eq_adjoint,InnerProductSpace.adjoint_rankOne]
  · filter_upwards [hq] with z hz
    obtain ⟨r,_,h⟩ := hz
    rw [h,Complex.conj_ofReal]

/-- Equation (11) on the entire compact-open branch of the original group scope. -/
theorem compactOpen_equation11 :
    compactOpenRealSpace m W b = (span ℝ (compactOpenPurePositive m W b)).topologicalClosure := by
  apply le_antisymm
  · intro A h
    obtain ⟨hs,hr⟩ := (compactOpenRealSpace_mem m W b A).mp h
    have hg : range (haarProjectorFamily m b) ⊆ compactOpenPurePositive m W b := by
      rintro _ ⟨i,rfl⟩
      exact haarProjectorFamily_purePositive m W b i
    exact (Submodule.topologicalClosure_mono (span_mono hg)) (compactOpen_KDReal_mem_realSpan m W b A hs hr)
  · exact (Submodule.topologicalClosure_minimal _ (span_le.mpr (fun A h => purePositive_mem_compactOpenRealSpace m W b h)) (compactOpenRealSpace_closed m W b))
end Spriet
