module
public import Global.Recovery

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical
namespace Spriet.Global
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem shrinking_mean {X : Type*} [TopologicalSpace X] (D : ℕ → Set X)
    (hc : IsCompact (D 0)) (hd : ∀ n, IsClosed (D n)) (hD : Antitone D)
    (f : X → E →L[ℂ] E) (hf : Continuous f) (A : E →L[ℂ] E) (hfix : ∀ x ∈ ⋂ n, D n, f x = A)
    {K : ℕ → Type*} [∀ n, MeasurableSpace (K n)] (μ : ∀ n, Measure (K n)) [∀ n, IsProbabilityMeasure (μ n)]
    (g : ∀ n, K n → X) (hg : ∀ n k, g n k ∈ D n) (hi : ∀ n, Integrable (fun k => f (g n k)) (μ n)) :
    Tendsto (fun n => ∫ k, f (g n k) ∂μ n) atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let bad := D 0 ∩ {x | ε/2 ≤ ‖f x - A‖}
  have hb : IsCompact bad := hc.inter_right (isClosed_le continuous_const (hf.sub continuous_const).norm)
  have hh : Disjoint bad (⋂ n, D n) := by
    rw [Set.disjoint_left]
    intro x hx h
    have hz := hx.2
    change ε/2 ≤ ‖f x-A‖ at hz
    rw [hfix x h,sub_self,norm_zero] at hz
    linarith
  obtain ⟨k,hk⟩ := hb.elim_directed_family_closed D hd hh hD.directed_ge
  filter_upwards [eventually_ge_atTop k] with n hn
  have bound (y : K n) : ‖f (g n y)-A‖ ≤ ε/2 := by
    apply le_of_not_ge
    exact fun h => Set.disjoint_left.mp hk ⟨hD (Nat.zero_le _) (hg n y),h⟩ (hD hn (hg n y))
  have havg := norm_integral_le_of_norm_le_const (μ := μ n) (Eventually.of_forall bound)
  rw [integral_sub (hi n) (integrable_const A),integral_const] at havg
  simp at havg
  exact (by simpa only [dist_eq_norm] using havg : dist (∫ k, f (g n k) ∂μ n) A ≤ ε/2).trans_lt (by linarith)

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]
variable (U V : ℕ → Subgroup G) (uc : ∀ n, IsCompact (U n : Set G)) (uo : ∀ n, IsOpen (U n : Set G))
  (vo : ∀ n, IsOpen (V n : Set G)) [∀ n, Fintype (Eq12.Block (U n) (V n))] (hUV : ∀ n, U n ≤ V n)
  (sep : ∀ n (x y : V n), x ≠ y → ∃ χ : V n →ₜ* Circle, χ x ≠ χ y)
  (hu : Antitone U) (hv : Monotone V)
variable {B : Type*} [Countable B] (b : HilbertBasis B ℂ (Lp ℂ 2 m))

include uc uo vo hUV sep hu hv in
/-- Shrinking actual Weyl subgroups recover the state in nuclear norm whenever their
intersection fixes it. This isolates the part that needs the characteristic support theorem. -/
theorem weyl_cofinal (μ : ∀ n, Measure (acting (U n) (V n))) [∀ n, (μ n).IsHaarMeasure]
    [∀ n, IsProbabilityMeasure (μ n)] (A : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (ha : A.IsPositive)
    (ht : HasSum (fun k => (inner ℂ (b k) (A (b k))).re) 1)
    (hfix : ∀ (s : G) (ζ : G →ₜ* Circle), (∀ n, s ∈ U n) → (∀ n, ζ ∈ dualWindow (V n)) →
      conjugate (weyl m s ζ).toContinuousLinearMap A = A) :
    Tendsto (fun n => haarAverage (fun h : acting (U n) (V n) => weyl m h.1 h.2) (μ n) A) atTop (𝓝 A) ∧
    Tendsto (fun n => Eq12.nuclearNorm (A - haarAverage (fun h : acting (U n) (V n) => weyl m h.1 h.2) (μ n) A)) atTop (𝓝 0) := by
  let K (n : ℕ) := acting (U n) (V n)
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let cK (n : ℕ) : CompactSpace (K n) := by
    let : CompactSpace (U n) := isCompact_iff_compactSpace.mp (uc n)
    let : CompactSpace (dualWindow (V n)) := isCompact_iff_compactSpace.mp (dualWindow_isCompact (V n) (vo n))
    exact inferInstanceAs (CompactSpace (U n × dualWindow (V n)))
  let bK (n : ℕ) : BorelSpace (K n) := by
    let : SecondCountableTopology (U n) := (Topology.IsInducing.subtypeVal (t := (U n : Set G))).secondCountableTopology
    exact inferInstanceAs (BorelSpace (U n × dualWindow (V n)))
  let g (n : ℕ) (k : K n) : K 0 :=
    (⟨k.1,hu (Nat.zero_le n) k.1.property⟩,⟨k.2,fun x hx => k.2.property x (hv (Nat.zero_le n) hx)⟩)
  let D (n : ℕ) : Set (K 0) := {k | (k.1 : G) ∈ U n ∧ (k.2 : G →ₜ* Circle) ∈ dualWindow (V n)}
  have hd (n : ℕ) : IsClosed (D n) := ((uc n).isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
    ((dualWindow_isCompact (V n) (vo n)).isClosed.preimage (continuous_subtype_val.comp continuous_snd))
  have hD : Antitone D := fun i j hij _ h => ⟨hu hij h.1,fun x hx => h.2 x (hv hij hx)⟩
  let f (k : K 0) := conjugate (weyl m k.1 k.2).toContinuousLinearMap A
  obtain ⟨u,hs,hA⟩ := positive_expansion b A ha ht
  have hn : (Eq12.nuclearCosts A).Nonempty := ⟨_,positive_cost u hs.summable hA⟩
  have hf (n : ℕ) : Continuous (fun k : K n => conjugate (weyl m k.1 k.2).toContinuousLinearMap A) :=
    continuous_conjugate _ (sector_resolution m (U n) (V n) (uc n) (uo n) (vo n) (hUV n) (sep n))
      _ (weight (U n) (V n)) (fun k i v => sector_eigen m (U n) (V n) (uc n) (uo n) (hUV n) i v k) A hn
  have hlim := shrinking_mean D (hd 0).isCompact hd hD f (hf 0) A
    (fun k hk => hfix _ _ (fun n => (Set.mem_iInter.mp hk n).1) (fun n => (Set.mem_iInter.mp hk n).2))
    μ g (fun _ k => ⟨k.1.property,k.2.property⟩)
    (fun n => (hf n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  let T (n : ℕ) := haarAverage (fun k : K n => weyl m k.1 k.2) (μ n) A
  have state (n : ℕ) := weyl_pinching m (U n) (V n) (uc n) (uo n) (vo n) (hUV n) (sep n) b (μ n) A ha ht
  exact ⟨hlim,positive_trace_norm_upgrade b T A (fun n => (state n).2.2.1) ha (fun n => (state n).2.2.2.1) ht hlim⟩

end Spriet.Global
