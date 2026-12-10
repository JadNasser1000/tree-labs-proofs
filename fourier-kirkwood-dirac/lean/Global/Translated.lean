module
public import Global.HaarAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical ComplexConjugate
namespace Spriet.Global
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (V : Subgroup G)
  (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
variable {N : Type*} [Countable N] (b : HilbertBasis N ℂ (Lp ℂ 2 m))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem integral_shift (a : G) (β χ : G →ₜ* Circle) (q : Lp ℂ 2 m) :
    groupFourierIntegral m (weyl m a β q) (β*χ) = conj (χ a : ℂ) * groupFourierIntegral m q χ := by
  unfold groupFourierIntegral
  rw [← integral_mul_left_eq_self (fun x => weyl m a β q x * conj ((β*χ) x : ℂ)) a,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_mul_left m a).quasiMeasurePreserving.ae (weyl_ae m a β q)] with x h
  rw [h,inv_mul_cancel_left]
  change (β (a*x) : ℂ) * q x * conj ((β (a*x) * χ (a*x) : Circle) : ℂ) = _
  have hunit : (β (a*x) : ℂ) * conj (β (a*x) : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  simp only [Circle.coe_mul,map_mul] at hunit ⊢
  linear_combination (q x * conj (χ a : ℂ) * conj (χ x : ℂ)) * hunit

/-- The translated Fourier column, for the same calibrated window transform used by the finite compression. -/
theorem shifted_column (a : G) (β : G →ₜ* Circle) (q : Lp ℂ 2 m) :
    ∀ᵐ χ ∂windowDualMeasure m V vc vo,
      windowPlancherel m V vc vo sep (weyl m a β q) (β*χ) =
        conj (χ a : ℂ) * windowPlancherel m V vc vo sep q χ := by
  let n := windowDualMeasure m V vc vo
  let F := windowPlancherel m V vc vo sep
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m V vc vo
  let H := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ (β * ·) (measurePreserving_mul_left n β)
  let ζ (χ : G →ₜ* Circle) := (χ a)⁻¹
  have hm : Measurable (fun χ => (ζ χ : ℂ)) := (continuous_subtype_val.comp (continuous_eval_const a).inv).measurable
  let L := (H.comp F.toLinearIsometry).comp (weyl m a β)
  let R := (phaseUnitary n ζ hm).toLinearIsometry.comp F.toLinearIsometry
  have eq : (L : Lp ℂ 2 m → Lp ℂ 2 n) = R := by
    apply (packetLp_dense m V vc vo sep).equalizer L.continuous R.continuous
    funext c
    let v := packetLp m V vc vo c
    have hv : Integrable (fun x => v x) m := by
      have hh := finite_packet_inversion m V vc vo c.support c Prod.fst Prod.snd
      apply hh.1.congr
      simpa only [← packetExpansion_sum] using (packetLp_ae m V vc vo c).symm
    have hw : Integrable (fun x => weyl m a β v x) m := by
      apply (((measurePreserving_mul_left m a⁻¹).integrable_comp_of_integrable hv).bdd_mul
        (continuous_subtype_val.comp β.continuous).aestronglyMeasurable (c := 1) (Eventually.of_forall fun _ => (Circle.norm_coe _).le)).congr
      exact (weyl_ae m a β v).symm
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (F (weyl m a β v)) (measurePreserving_mul_left n β),
      (measurePreserving_mul_left n β).quasiMeasurePreserving.ae (windowPlancherel_integrable m V vc vo sep _ hw),
      phaseUnitary_ae n ζ hm (F v),windowPlancherel_integrable m V vc vo sep _ hv] with χ h1 h2 h3 h4
    change H (F (weyl m a β v)) χ = phaseUnitary n ζ hm (F v) χ
    rw [show H (F (weyl m a β v)) χ = F (weyl m a β v) (β*χ) from h1,show F (weyl m a β v) (β*χ) = _ from h2,h3,
      show F v χ = _ from h4,integral_shift]
    rw [show (ζ χ : ℂ) = _ from Circle.coe_inv_eq_conj (χ a)]
  have he := congrFun eq q
  change H (F (weyl m a β q)) = phaseUnitary n ζ hm (F q) at he
  filter_upwards [Lp.coeFn_compMeasurePreserving (F (weyl m a β q)) (measurePreserving_mul_left n β),
    phaseUnitary_ae n ζ hm (F q)] with χ h1 h2
  change F (weyl m a β q) (β*χ) = _
  rw [← show H (F (weyl m a β q)) χ = F (weyl m a β q) (β*χ) from h1,he,h2,show (ζ χ : ℂ) = _ from Circle.coe_inv_eq_conj (χ a)]

/-- Pull the actual phase-space symbol back by forward displacement. -/
def shiftKD (a : G) (β : G →ₜ* Circle) :
    Lp ℂ 2 (m.prod (windowDualMeasure m V vc vo)) →ₗᵢ[ℂ] Lp ℂ 2 (m.prod (windowDualMeasure m V vc vo)) := by
  let n := windowDualMeasure m V vc vo
  let : n.IsHaarMeasure := windowDualMeasure_haar m V vc vo
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  change Lp ℂ 2 (m.prod n) →ₗᵢ[ℂ] Lp ℂ 2 (m.prod n)
  exact Lp.compMeasurePreservingₗᵢ ℂ _ ((measurePreserving_mul_left m a).prod (measurePreserving_mul_left n β))

omit [T2Space G] in
theorem shiftKD_ae (a : G) (β : G →ₜ* Circle) (D : Lp ℂ 2 (m.prod (windowDualMeasure m V vc vo))) :
    shiftKD m V vc vo a β D =ᵐ[m.prod (windowDualMeasure m V vc vo)] fun z => D (a*z.1,β*z.2) := by
  let n := windowDualMeasure m V vc vo
  let : n.IsHaarMeasure := windowDualMeasure_haar m V vc vo
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  exact Lp.coeFn_compMeasurePreserving D ((measurePreserving_mul_left m a).prod (measurePreserving_mul_left n β))

theorem translated_rank_symbol (a : G) (β : G →ₜ* Circle) (p q : Lp ℂ 2 m) :
    let D := windowOperatorKD m V vc vo sep b
    let W := weyl m a β
    shiftKD m V vc vo a β (D (kernelToHS b (rankKernel (W p) (W q)))) = D (kernelToHS b (rankKernel p q)) := by
  intro D W
  let n := windowDualMeasure m V vc vo
  let : n.IsHaarMeasure := windowDualMeasure_haar m V vc vo
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let F := windowPlancherel m V vc vo sep
  let h := (measurePreserving_mul_left m a).prod (measurePreserving_mul_left n β)
  apply Lp.ext
  filter_upwards [shiftKD_ae m V vc vo a β (D (kernelToHS b (rankKernel (W p) (W q)))),
    h.quasiMeasurePreserving.ae (windowKD_rankOne m V vc vo sep b (W p) (W q)),
    windowKD_rankOne m V vc vo sep b p q,
    (Measure.quasiMeasurePreserving_snd (μ := m) (ν := n)).ae (shifted_column m V vc vo sep a β q),
    (Measure.quasiMeasurePreserving_fst (μ := m) (ν := n)).ae
      ((measurePreserving_mul_left m a).quasiMeasurePreserving.ae (weyl_ae m a β p))] with z h1 h2 h3 h4 h5
  change D (kernelToHS b (rankKernel (W p) (W q))) (a*z.1,β*z.2) = _ at h2
  change D (kernelToHS b (rankKernel p q)) z = _ at h3
  change W p (a*z.1) = _ at h5
  change F (W q) (β*z.2) = _ at h4
  rw [h1,h2,h3]
  change conj (((β*z.2) (a*z.1) : Circle) : ℂ) * (W p (a*z.1) * conj (F (W q) (β*z.2))) = _
  rw [h4,h5,inv_mul_cancel_left]
  change conj ((β (a*z.1) * z.2 (a*z.1) : Circle) : ℂ) * _ = _
  have unit (c : Circle) : conj (c : ℂ) * (c : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  have hz := unit (β (a*z.1))
  simp only [Circle.coe_mul,map_mul,Complex.conj_conj] at hz ⊢
  linear_combination (conj (z.2 z.1 : ℂ) * p z.1 * conj (F q z.2)) *
    ((conj (z.2 a : ℂ) * (z.2 a : ℂ)) * hz + (unit (z.2 a)))

end Spriet.Global
