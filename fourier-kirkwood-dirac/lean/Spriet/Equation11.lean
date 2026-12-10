module
public import Spriet.NoWindowIncidence
public import Spriet.AllGroupsPackets
public import Spriet.CompactOpenRealSpan
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Submodule
open scoped Classical ComplexConjugate
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

/-- All pure normalized states with nonnegative position/Fourier KD symbol. -/
def sprietPurePositive : Set (HSOperators m b) :=
  {A | ∃ v : Lp ℂ 2 m, ‖v‖ = 1 ∧ A = kernelToHS b (rankKernel v v) ∧
    ∀ᵐ z ∂m.prod (sprietDualHaar m), ∃ r : ℝ, 0 ≤ r ∧ sprietKD m b A z = (r : ℂ)}

theorem haarProjectorFamily_sprietPurePositive (i : OpenWindows G × (G × (G →ₜ* Circle))) :
    haarProjectorFamily m b i ∈ sprietPurePositive m b := by
  rcases i with ⟨U,a,η⟩
  let v := windowHaarPacket m U.1 U.2.1 U.2.2 a η
  refine ⟨v,windowHaarPacket_unit m U.1 U.2.1 U.2.2 a η,rfl,?_⟩
  filter_upwards [sprietKD_packet_symbol m b U.1 U.2.1 U.2.2 a η] with z hz
  change sprietKD m b (kernelToHS b (rankKernel v v)) z = _ at hz
  change ∃ r : ℝ, 0 ≤ r ∧ sprietKD m b (kernelToHS b (rankKernel v v)) z = (r : ℂ)
  rw [hz]
  split_ifs
  · exact ⟨1,zero_le_one,by simp⟩
  · exact ⟨0,le_rfl,by simp⟩

/-- The closed real subspace cut out by adjoint symmetry and KD reality. -/
def sprietRealSpace : Submodule ℝ (HSOperators m b) :=
  let B := (kernelIsometry b).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let Q := (sprietKD m b).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let n := m.prod (sprietDualHaar m)
  ((kernelAdjoint m - ContinuousLinearMap.id ℝ _).comp B).ker ⊓
    ((conjugateLp n - ContinuousLinearMap.id ℝ _).comp Q).ker

theorem sprietRealSpace_closed : IsClosed (sprietRealSpace m b : Set (HSOperators m b)) :=
  (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)

theorem sprietRealSpace_mem (A : HSOperators m b) :
    A ∈ sprietRealSpace m b ↔ IsSelfAdjoint (hsUnderlying b A) ∧
      ∀ᵐ z ∂m.prod (sprietDualHaar m), conj (sprietKD m b A z) = sprietKD m b A z := by
  let K := (kernelIsometry b).symm A
  let q := sprietKD m b A
  let p := m.prod (sprietDualHaar m)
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

theorem sprietPurePositive_mem_realSpace {A : HSOperators m b} (h : A ∈ sprietPurePositive m b) :
    A ∈ sprietRealSpace m b := by
  obtain ⟨v,_,rfl,hq⟩ := h
  apply (sprietRealSpace_mem m b _).mpr
  constructor
  · change star (kernelOperator (rankKernel v v)) = kernelOperator (rankKernel v v)
    rw [kernelOperator_rankOne,ContinuousLinearMap.star_eq_adjoint,InnerProductSpace.adjoint_rankOne]
  · filter_upwards [hq] with z hz
    obtain ⟨r,_,h⟩ := hz
    rw [h,Complex.conj_ofReal]

/-- Equation (11) for every Hausdorff second-countable locally compact abelian group. -/
theorem equation11 :
    sprietRealSpace m b = (span ℝ (sprietPurePositive m b)).topologicalClosure := by
  apply le_antisymm
  · intro A h
    obtain ⟨hs,hr⟩ := (sprietRealSpace_mem m b A).mp h
    have hg : range (haarProjectorFamily m b) ⊆ sprietPurePositive m b := by
      rintro _ ⟨i,rfl⟩
      exact haarProjectorFamily_sprietPurePositive m b i
    by_cases hw : Nonempty (OpenWindows G)
    · obtain ⟨W⟩ := hw
      apply (Submodule.topologicalClosure_mono (span_mono hg))
      exact incidence_haar_real_synthesis m b (sprietDualHaar m) (fourierPlancherel m) W
        lca_character_separation (fourierPlancherel_integral m) A
        (fourierKD_characteristic_support m b _ _ (fourierPlancherel_integral m) A hs hr)
        (fourierKD_characteristic_reversal m b A hs hr)
    · rw [noWindow_kdReal_eq_zero m b hw A hs hr]
      exact Submodule.zero_mem _
  · exact (Submodule.topologicalClosure_minimal _ (span_le.mpr (fun A h => sprietPurePositive_mem_realSpace m b h)) (sprietRealSpace_closed m b))
end Spriet
