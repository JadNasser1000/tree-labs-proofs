module
public import Global.Mixtures

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical
namespace Spriet.Global
universe u
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] {B : Type*} [Countable B] (b : HilbertBasis B ℂ (Lp ℂ 2 m))

/-- The calibrated predicate used for compression and for all of its pure atoms is
independent of which compact-open window provides the Fourier realization. -/
theorem positivity_consistent (V W : Subgroup G) (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
    (wc : IsCompact (W : Set G)) (wo : IsOpen (W : Set G))
    (vs : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
    (ws : ∀ x y : W, x ≠ y → ∃ χ : W →ₜ* Circle, χ x ≠ χ y) (A : HSOperators m b) :
    kdPositive m V vc vo vs b A ↔ kdPositive m W wc wo ws b A := by
  let n := windowDualMeasure m V vc vo
  let p := windowDualMeasure m W wc wo
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m V vc vo
  let : p.IsHaarMeasure := windowDualMeasure_haar m W wc wo
  let P := packetLp m V vc vo
  have hi (c : PacketCoeffs G) : Integrable (fun x => P c x) m := by
    apply (finite_packet_inversion m V vc vo c.support c Prod.fst Prod.snd).1.congr
    simpa only [← packetExpansion_sum] using (packetLp_ae m V vc vo c).symm
  let test (ν : Measure (G →ₜ* Circle)) [SFinite ν] (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 ν) :=
    let D := (phaseUnitary (m.prod ν) _ kdPhase_measurable) (partialKernelUnitary b F ((kernelIsometry b).symm A))
    ∀ᵐ z ∂m.prod ν, 0 ≤ (D z).re ∧ (D z).im = 0
  have compare (ν τ : Measure (G →ₜ* Circle)) [SFinite ν] [SFinite τ]
      (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (H : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 τ)
      (eq : ν = τ) (f : ∀ c, F (P c) =ᵐ[ν] groupFourierIntegral m (P c))
      (g : ∀ c, H (P c) =ᵐ[τ] groupFourierIntegral m (P c)) : test ν F ↔ test τ H := by
    subst τ
    have he : (F : _ → _) = H := (packetLp_dense m V vc vo vs).equalizer F.continuous H.continuous
      (funext fun c => Lp.ext ((f c).trans (g c).symm))
    have e : F = H := LinearIsometryEquiv.ext (congrFun he)
    rw [e]
  exact compare n p (windowPlancherel m V vc vo vs) (windowPlancherel m W wc wo ws)
    (windowDualMeasure_independent m V W vc vo wc wo)
    (fun c => windowPlancherel_integrable m V vc vo vs _ (hi c))
    (fun c => windowPlancherel_integrable m W wc wo ws _ (hi c))

variable (U V : ℕ → Subgroup G) (uc : ∀ n, IsCompact (U n : Set G)) (uo : ∀ n, IsOpen (U n : Set G))
  (vc : ∀ n, IsCompact (V n : Set G)) (vo : ∀ n, IsOpen (V n : Set G))
  [∀ n, Fintype (Eq12.Block (U n) (V n))] (hUV : ∀ n, U n ≤ V n)
  (sep : ∀ n (x y : V n), x ≠ y → ∃ χ : V n →ₜ* Circle, χ x ≠ χ y)
  (hu : Antitone U) (hv : Monotone V)

include uc uo vc vo hUV sep hu hv in
/-- The window argument through an actual sequence of finite convex combinations,
all using one fixed KD predicate. The limiting stabilizer is a named hypothesis. -/
theorem conditional_state_approximation
    (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
      IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H)
    (μ : ∀ n, Measure (acting (U n) (V n))) [∀ n, (μ n).IsHaarMeasure] [∀ n, IsProbabilityMeasure (μ n)]
    (A : HSOperators m b) (ha : (hsUnderlying b A).IsPositive) (hA : kdPositive m (V 0) (vc 0) (vo 0) (sep 0) b A)
    (ht : HasSum (fun k => (inner ℂ (b k) (hsUnderlying b A (b k))).re) 1)
    (hfix : ∀ (s : G) (ζ : G →ₜ* Circle), (∀ n, s ∈ U n) → (∀ n, ζ ∈ dualWindow (V n)) →
      conjugate (weyl m s ζ).toContinuousLinearMap (hsUnderlying b A) = hsUnderlying b A) :
    ∃ T : ℕ → Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m, (∀ n, finiteAtoms (pureClass m (V 0) (vc 0) (vo 0) (sep 0) b) 1 (T n)) ∧
      Tendsto (fun n => Eq12.nuclearNorm (hsUnderlying b A - T n)) atTop (𝓝 0) := by
  let P (n : ℕ) := haarAverage (fun k : acting (U n) (V n) => weyl m k.1 k.2) (μ n) (hsUnderlying b A)
  have agree (n : ℕ) := positivity_consistent m b (V 0) (V n) (vc 0) (vo 0) (vc n) (vo n) (sep 0) (sep n)
  have h (n : ℕ) := normalized_mixtures m (U n) (V n) (uc n) (uo n) (vc n) (vo n) (sep n) b chain
    (hUV n) (μ n) A ha ((agree n A).mp hA) ht
  choose T hT oT _ using h
  have small (n : ℕ) : ∃ s, dist (P n) (T n s) < 1/((n:ℝ)+1) := by
    obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp (oT n) (1/((n:ℝ)+1)) (by positivity)).exists
    exact ⟨s,(dist_comm (P n) (T n s)).trans_lt hs⟩
  choose s hs using small
  have go (n : ℕ) : finiteAtoms (pureClass m (V 0) (vc 0) (vo 0) (sep 0) b) 1 (T n (s n)) := by
    obtain ⟨I,hI,w,v,hw,hv',hp,hm,he⟩ := hT n (s n)
    exact ⟨I,hI,w,v,hw,hv',fun k => (agree n _).mpr (hp k),hm,he⟩
  have hP := (weyl_cofinal m U V uc uo vo hUV sep hu hv b μ (hsUnderlying b A) ha ht hfix).1
  have hop : Tendsto (fun n => T n (s n)) atTop (𝓝 (hsUnderlying b A)) := hP.congr_dist
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ => dist_nonneg) (fun n => (hs n).le))
  exact ⟨_,go,positive_trace_norm_upgrade b _ _ (fun n => (finite_atoms_trace b (go n)).1)
    ha (fun n => (finite_atoms_trace b (go n)).2) ht hop⟩

end Spriet.Global
