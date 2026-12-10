module
public import Compact12.Windows
public import Compact12.Stabilizer
@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Classical Topology ComplexConjugate
namespace Spriet.Compact12
open Global
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (W : OpenWindows G)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

theorem compactOpen_state_approximation (chain : windowChain (G := G)) (A : HSOperators m b)
    (ha : (hsUnderlying b A).IsPositive)
    (hq : kdPositive m W.1 W.2.1 W.2.2 (compactOpen_separation m W) b A)
    (ht : HasSum (fun k => (inner ℂ (b k) (hsUnderlying b A (b k))).re) 1) :
    ∃ T : ℕ → Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m,
      (∀ n, finiteAtoms (pureClass m W.1 W.2.1 W.2.2 (compactOpen_separation m W) b) 1 (T n)) ∧
      Tendsto (fun n => Eq12.nuclearNorm (hsUnderlying b A - T n)) atTop (𝓝 0) := by
  obtain ⟨U,V,_,hzero,hu,hv,hUV,cofinal⟩ := cofinal_windows W chain
  let f (n : ℕ) : Fintype (Eq12.Block (U n).1 (V n).1) :=
    @Fintype.ofFinite _ (Eq12.block_finite _ _ (U n).2.2 (V n).2.1)
  choose μ hμ hp using fun n => window_probability (U n).1 (V n).1 (U n).2.1 (V n).2.2
  have hq' : kdPositive m (V 0).1 (V 0).2.1 (V 0).2.2 (compactOpen_separation m (V 0)) b A := by
    rwa [hzero]
  have hr : ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2),
      conj (compactOpenKD m W b A z) = compactOpenKD m W b A z := by
    filter_upwards [hq] with z hz
    exact Complex.conj_eq_iff_im.mpr hz.2
  have h := conditional_state_approximation m b (fun n => (U n).1) (fun n => (V n).1)
    (fun n => (U n).2.1) (fun n => (U n).2.2) (fun n => (V n).2.1) (fun n => (V n).2.2)
    hUV (fun n => compactOpen_separation m (V n)) hu hv chain μ A ha hq' ht (by
      intro s ζ hs hz
      apply limiting_weyl_fixes m b W s ζ _ _ A ha.isSelfAdjoint hr
      · intro H
        obtain ⟨n,h₁,_⟩ := cofinal H
        exact h₁ (hs n)
      · intro H x hx
        obtain ⟨n,_,h₂⟩ := cofinal H
        exact hz n x (h₂ hx))
  obtain ⟨T,hT,hl⟩ := h
  refine ⟨T,fun n => ?_,hl⟩
  obtain ⟨K,i,w,v,hw,hv',hg,h₁,he⟩ := hT n
  exact ⟨K,i,w,v,hw,hv',fun k => (positivity_consistent m b (V 0).1 W.1
    (V 0).2.1 (V 0).2.2 W.2.1 W.2.2 (compactOpen_separation m (V 0)) (compactOpen_separation m W) _).mp (hg k),h₁,he⟩
end Spriet.Compact12
