module
public import Global.States

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical ComplexConjugate ENNReal
namespace Spriet.Global
variable {B E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
abbrev columns (B E : Type*) [NormedAddCommGroup E] := lp (fun _ : B => E) 2

def pack (u : B → E) (h : Summable fun k => ‖u k‖^2) : columns B E :=
  ⟨u,memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h)⟩

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem columns_energy (v : columns B E) : HasSum (fun k => ‖v k‖^2) (‖v‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v

omit [CompleteSpace E] in
theorem columns_converge {X : Type*} {l : Filter X} (u : X → columns B E) (v : columns B E)
    (hn : ∀ x, ‖u x‖ = ‖v‖) (hc : ∀ k, Tendsto (fun x => u x k) l (𝓝 (v k))) :
    Tendsto u l (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp (lp.hasSum_single ENNReal.ofNat_ne_top v) (ε/3) (by positivity)).exists
  let w := ∑ k ∈ s, lp.single 2 k (v k)
  change dist w v < ε/3 at hs
  have hinner : Tendsto (fun x => inner ℂ (u x) w) l (𝓝 (inner ℂ v w)) := by
    simp only [w,inner_sum,lp.inner_single_right]
    exact tendsto_finsetSum _ fun k _ => (hc k).inner tendsto_const_nhds
  have hsq : Tendsto (fun x => ‖u x - w‖^2) l (𝓝 (‖v - w‖^2)) := by
    simp only [norm_sub_sq (𝕜 := ℂ),hn]
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp hinner))).add_const _)
  have hd : Tendsto (fun x => dist (u x) w) l (𝓝 (dist v w)) := by
    simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hw : dist v w < ε/3 := (dist_comm v w) ▸ hs
  filter_upwards [hd.eventually_lt tendsto_const_nhds (show dist v w < 2*ε/3 by linarith)] with x hx
  exact (dist_triangle (u x) w v).trans_lt (by linarith)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem columns_holder (u v : columns B E) :
    Summable (fun k => ‖u k‖ * ‖v k‖) ∧ (∑' k, ‖u k‖ * ‖v k‖) ≤ ‖u‖ * ‖v‖ :=
  lp.tsum_mul_le_mul_norm (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two) u v

theorem column_difference_bound [Countable B] (u v : columns B E) (A C : E →L[ℂ] E)
    (hA : HasSum (fun k => rankOne ℂ (u k) (u k)) A) (hC : HasSum (fun k => rankOne ℂ (v k) (v k)) C) :
    Eq12.nuclearNorm (A-C) ≤ ‖u-v‖ * ‖u‖ + ‖v‖ * ‖u-v‖ := by
  let e := (equivShrink.{0} B).symm
  let : Countable (Shrink.{0} B) := e.injective.countable
  let d := u-v
  have hd (k : B) : d k = u k - v k := rfl
  have h (k : B) : rankOne ℂ (d k) (u k) + rankOne ℂ (v k) (d k) =
      rankOne ℂ (u k) (u k) - rankOne ℂ (v k) (v k) := by simp [hd,rankOne,map_sub]
  have hr := hA.sub hC
  have hsmall : HasSum (fun k : Shrink.{0} B => rankOne ℂ (d (e k)) (u (e k)) + rankOne ℂ (v (e k)) (d (e k))) (A-C) := by
    simp only [h]
    exact e.hasSum_iff.mpr hr
  have hdu := columns_holder d u
  have hvd := columns_holder v d
  have hw := Eq12.nuclear_two_series (fun k => d (e k)) (fun k => u (e k)) (fun k => v (e k)) (fun k => d (e k))
    (e.summable_iff.mpr hdu.1) (e.summable_iff.mpr hvd.1) (A-C) hsmall
  have hb := csInf_le ⟨0,Eq12.nuclear_costs_nonneg _⟩ hw
  rw [e.tsum_eq (fun k => ‖d k‖*‖u k‖),e.tsum_eq (fun k => ‖v k‖*‖d k‖)] at hb
  exact hb.trans (add_le_add hdu.2 hvd.2)

theorem positive_trace_norm_upgrade {X : Type*} {l : Filter X} [Countable B] (b : HilbertBasis B ℂ E)
    (T : X → E →L[ℂ] E) (A : E →L[ℂ] E) (hT : ∀ x, (T x).IsPositive) (hA : A.IsPositive)
    (tT : ∀ x, HasSum (fun k => (inner ℂ (b k) (T x (b k))).re) 1)
    (tA : HasSum (fun k => (inner ℂ (b k) (A (b k))).re) 1) (ht : Tendsto T l (𝓝 A)) :
    Tendsto (fun x => Eq12.nuclearNorm (A-T x)) l (𝓝 0) := by
  have vH := sqrt_columns b A hA tA
  have uH (x : X) := sqrt_columns b (T x) (hT x) (tT x)
  let v := pack _ vH.1.summable
  let u (x : X) := pack _ (uH x).1.summable
  have hv : ‖v‖ = 1 := by nlinarith [(columns_energy v).unique vH.1,norm_nonneg v]
  have hu (x : X) : ‖u x‖ = 1 := by nlinarith [(columns_energy (u x)).unique (uH x).1,norm_nonneg (u x)]
  have hroot : Tendsto (fun x => CFC.sqrt (T x)) l (𝓝 (CFC.sqrt A)) :=
    (CFC.continuousOn_sqrt.continuousWithinAt (ContinuousLinearMap.nonneg_iff_isPositive.mpr hA)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun x => ContinuousLinearMap.nonneg_iff_isPositive.mpr (hT x)⟩)
  have hcols := columns_converge u v (fun x => (hu x).trans hv.symm)
    (fun k => ((ContinuousLinearMap.apply ℂ E (b k)).continuous.tendsto _).comp hroot)
  have hdiff : Tendsto (fun x => ‖v - u x‖) l (𝓝 0) := by simpa using ((tendsto_const_nhds (x := v)).sub hcols).norm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hdiff.add hdiff)
  · exact fun _ => Real.sInf_nonneg (Eq12.nuclear_costs_nonneg _)
  · intro x
    simpa only [hv,hu,one_mul,mul_one] using column_difference_bound v (u x) A (T x) vH.2 (uH x).2

end Spriet.Global
