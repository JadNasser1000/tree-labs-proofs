module
public import Eq12.LiftSymbol
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology Classical
namespace Spriet.Eq12
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- All absolutely summable rank-one representation costs for the actual bounded operator.
The index may be any countable small type, including the union of two such types. -/
def nuclearCosts (A : E →L[ℂ] E) : Set ℝ := {t | ∃ (I : Type) (_ : Countable I) (u v : I → E),
  Summable (fun i => ‖u i‖*‖v i‖) ∧ HasSum (fun i => rankOne ℂ (u i) (v i)) A ∧
    t = ∑' i, ‖u i‖*‖v i‖}

/-- The nuclear representation formula for the Hilbert-space trace norm on its natural domain. -/
def nuclearNorm (A : E →L[ℂ] E) := sInf (nuclearCosts A)

omit [CompleteSpace E] in
theorem nuclear_costs_nonneg (A : E →L[ℂ] E) : ∀ t ∈ nuclearCosts A, 0 ≤ t := by
  rintro t ⟨I,_,u,v,_,_,rfl⟩
  exact tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Two independent rank-one series may be concatenated without any loss of nuclear cost. -/
theorem nuclear_two_series {I : Type} [Countable I] (u v s t : I → E)
    (hu : Summable (fun i => ‖u i‖*‖v i‖)) (hs : Summable (fun i => ‖s i‖*‖t i‖))
    (A : E →L[ℂ] E) (hA : HasSum (fun i => rankOne ℂ (u i) (v i) + rankOne ℂ (s i) (t i)) A) :
    (∑' i, ‖u i‖*‖v i‖) + (∑' i, ‖s i‖*‖t i‖) ∈ nuclearCosts A := by
  let x : I ⊕ I → E := Sum.elim u s
  let y : I ⊕ I → E := Sum.elim v t
  let r := fun k : I ⊕ I => rankOne ℂ (x k) (y k)
  let c := fun k : I ⊕ I => ‖x k‖*‖y k‖
  have hcost : HasSum c ((∑' i, ‖u i‖*‖v i‖) + (∑' i, ‖s i‖*‖t i‖)) :=
    HasSum.sum (f := c) hu.hasSum hs.hasSum
  have hu' : Summable (fun i => rankOne ℂ (u i) (v i)) := hu.of_norm_bounded (by simp)
  have hs' : Summable (fun i => rankOne ℂ (s i) (t i)) := hs.of_norm_bounded (by simp)
  have hadd := (hu'.hasSum.add hs'.hasSum).unique hA
  refine ⟨I ⊕ I,inferInstance,x,y,hcost.summable,?_,hcost.tsum_eq.symm⟩
  rw [← hadd]
  exact HasSum.sum (f := r) hu'.hasSum hs'.hasSum

/-- Passing a nuclear series through actual left and right multiplication. -/
theorem conjugate_hasSum {I : Type} {u v : I → E} {A : E →L[ℂ] E}
    (hA : HasSum (fun i => rankOne ℂ (u i) (v i)) A) (R : E →L[ℂ] E) :
    HasSum (fun i => rankOne ℂ (R (u i)) (R (v i))) (R.comp (A.comp R.adjoint)) := by
  let L := (ContinuousLinearMap.compL ℂ E E E R).comp ((ContinuousLinearMap.compL ℂ E E E).flip R.adjoint)
  have h := hA.map L L.continuous
  change HasSum (fun i => R.comp ((rankOne ℂ (u i) (v i)).comp R.adjoint)) (R.comp (A.comp R.adjoint)) at h
  simpa only [rankOne_comp,ContinuousLinearMap.adjoint_adjoint,comp_rankOne] using h

/-- Strong contraction convergence gives convergence of conjugated actual nuclear operators
in nuclear norm, at any contraction S and for arbitrary nets. -/
theorem nuclear_conjugation_tendsto {X : Type*} {l : Filter X} (R : X → E →L[ℂ] E) (S A : E →L[ℂ] E)
    (hc : ∀ x y, ‖R x y‖ ≤ ‖y‖) (hs : ∀ y, ‖S y‖ ≤ ‖y‖)
    (hr : ∀ y, Tendsto (fun x => R x y) l (𝓝 (S y))) (hn : (nuclearCosts A).Nonempty) :
    Tendsto (fun x => nuclearNorm (S.comp (A.comp S.adjoint) - (R x).comp (A.comp (R x).adjoint))) l (𝓝 0) ∧
      ∀ x, (nuclearCosts (S.comp (A.comp S.adjoint) - (R x).comp (A.comp (R x).adjoint))).Nonempty := by
  obtain ⟨_,I,_,u,v,hcst,hA,_⟩ := hn
  let d (x : X) (i : I) := ‖S (u i) - R x (u i)‖ * ‖S (v i)‖
  let e (x : X) (i : I) := ‖R x (u i)‖ * ‖S (v i) - R x (v i)‖
  let major (i : I) := 2 * (‖u i‖ * ‖v i‖)
  have hM : Summable major := hcst.mul_left 2
  have bound (x : X) (w : E) : ‖S w - R x w‖ ≤ 2*‖w‖ :=
    (norm_sub_le _ _).trans (by linarith [hs w,hc x w])
  have hd (x i) : d x i ≤ major i := by
    change _ * _ ≤ 2 * (_ * _)
    rw [← mul_assoc]
    exact mul_le_mul (bound _ _) (hs _) (norm_nonneg _) (by positivity)
  have he (x i) : e x i ≤ major i := by
    change _ * _ ≤ 2 * (_ * _)
    rw [mul_left_comm]
    exact mul_le_mul (hc _ _) (bound _ _) (norm_nonneg _) (norm_nonneg _)
  have td (i : I) : Tendsto (d · i) l (𝓝 0) := by
    simpa [d] using ((tendsto_const_nhds (x := S (u i))).sub (hr (u i))).norm.mul (tendsto_const_nhds (x := ‖S (v i)‖))
  have te (i : I) : Tendsto (e · i) l (𝓝 0) := by
    simpa [e] using (hr (u i)).norm.mul (((tendsto_const_nhds (x := S (v i))).sub (hr (v i))).norm)
  have hdl : Tendsto (fun x => ∑' i, d x i) l (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hM td
      (Eventually.of_forall fun x i => (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_le (hd x i))
  have hel : Tendsto (fun x => ∑' i, e x i) l (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hM te
      (Eventually.of_forall fun x i => (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_le (he x i))
  have hw (x : X) : (∑' i, d x i) + (∑' i, e x i) ∈
      nuclearCosts (S.comp (A.comp S.adjoint) - (R x).comp (A.comp (R x).adjoint)) := by
    apply nuclear_two_series (fun i => S (u i) - R x (u i)) (fun i => S (v i)) (fun i => R x (u i)) (fun i => S (v i) - R x (v i))
      (Summable.of_nonneg_of_le (fun _ => by positivity) (hd x) hM)
      (Summable.of_nonneg_of_le (fun _ => by positivity) (he x) hM)
    have hdif := (conjugate_hasSum hA S).sub (conjugate_hasSum hA (R x))
    convert hdif using 2 with i
    simp [map_sub,rankOne]
  refine ⟨?_,fun x => ⟨_,hw x⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hdl.add hel)
    (fun _ => Real.sInf_nonneg (nuclear_costs_nonneg _))
    (fun x => csInf_le ⟨0,nuclear_costs_nonneg _⟩ (hw x))

omit [CompleteSpace E] in
/-- On its domain the nuclear norm controls the ambient operator norm. -/
theorem opNorm_le_nuclearNorm {A : E →L[ℂ] E} (h : (nuclearCosts A).Nonempty) : ‖A‖ ≤ nuclearNorm A := by
  apply le_csInf h
  rintro _ ⟨I,_,u,v,hc,hA,rfl⟩
  rw [← hA.tsum_eq]
  simpa only [norm_rankOne] using norm_tsum_le_tsum_norm (f := fun i => rankOne ℂ (u i) (v i))
    (by simpa only [norm_rankOne] using hc)

omit [CompleteSpace E] in
/-- Exact nuclear norm of every rank-one operator, including zero. -/
theorem nuclearNorm_rankOne (u v : E) : nuclearNorm (rankOne ℂ u v) = ‖u‖*‖v‖ := by
  have hc : ‖u‖*‖v‖ ∈ nuclearCosts (rankOne ℂ u v) := by
    refine ⟨Unit,inferInstance,fun _ => u,fun _ => v,(hasSum_fintype (fun _ : Unit => ‖u‖*‖v‖)).summable,?_,?_⟩
    · simp
    · simp
  apply le_antisymm (csInf_le ⟨0,nuclear_costs_nonneg _⟩ hc)
  change ‖u‖*‖v‖ ≤ nuclearNorm (rankOne ℂ u v)
  rw [← norm_rankOne (𝕜 := ℂ)]
  exact opNorm_le_nuclearNorm ⟨_,hc⟩

/-- Uniform nuclear-norm recovery on shrinking closed windows for a strongly continuous
family of contractions. The limiting intersection need only fix A under conjugation. -/
theorem nuclear_window_uniform {X : Type*} [TopologicalSpace X]
    (D : ℕ → Set X) (hc : IsCompact (D 0)) (hd : ∀ n, IsClosed (D n)) (hD : Antitone D)
    (R : X → E →L[ℂ] E) (hr : ∀ x y, ‖R x y‖ ≤ ‖y‖) (hs : ∀ y, Continuous (fun x => R x y))
    (A : E →L[ℂ] E) (hA : (nuclearCosts A).Nonempty)
    (hfix : ∀ z ∈ ⋂ n, D n, (R z).comp (A.comp (R z).adjoint) = A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ D n, nuclearNorm (A - (R z).comp (A.comp (R z).adjoint)) < ε := by
  let good := {z | nuclearNorm (A - (R z).comp (A.comp (R z).adjoint)) < ε}
  let bad := D 0 ∩ (interior good)ᶜ
  have hb : IsCompact bad := hc.inter_right isOpen_interior.isClosed_compl
  have hh : Disjoint bad (⋂ n, D n) := by
    rw [Set.disjoint_left]
    intro x hx hmem
    have ht := (nuclear_conjugation_tendsto (l := 𝓝 x) R (R x) A hr (hr x) (fun y => (hs y).continuousAt) hA).1
    rw [hfix x hmem] at ht
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (ht.eventually_lt tendsto_const_nhds hε))
  obtain ⟨k,hk⟩ := hb.elim_directed_family_closed D hd hh hD.directed_ge
  filter_upwards [eventually_ge_atTop k] with n hn x hx
  have hxi : x ∈ interior good := by
    by_contra h
    exact (Set.disjoint_left.mp hk) ⟨hD (Nat.zero_le _) hx,h⟩ (hD hn hx)
  exact interior_subset hxi

/-- Actual scalar mean of the nuclear distance under window-supported probability
measures. Integrability of the scalar distance is an explicit hypothesis. -/
theorem nuclear_window_mean_distance {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (D : ℕ → Set X) (hc : IsCompact (D 0)) (hd : ∀ n, IsClosed (D n)) (hD : Antitone D)
    (R : X → E →L[ℂ] E) (hr : ∀ x y, ‖R x y‖ ≤ ‖y‖) (hs : ∀ y, Continuous (fun x => R x y))
    (A : E →L[ℂ] E) (hA : (nuclearCosts A).Nonempty)
    (hfix : ∀ z ∈ ⋂ n, D n, (R z).comp (A.comp (R z).adjoint) = A)
    (μ : ℕ → MeasureTheory.Measure X) [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
    (hμ : ∀ n, ∀ᵐ x ∂μ n, x ∈ D n)
    (hi : ∀ n, MeasureTheory.Integrable (fun x => nuclearNorm (A - (R x).comp (A.comp (R x).adjoint))) (μ n)) :
    Tendsto (fun n => ∫ x, nuclearNorm (A - (R x).comp (A.comp (R x).adjoint)) ∂μ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [nuclear_window_uniform D hc hd hD R hr hs A hA hfix (half_pos hε)] with n hn
  have hnneg (x : X) : 0 ≤ nuclearNorm (A - (R x).comp (A.comp (R x).adjoint)) := Real.sInf_nonneg (nuclear_costs_nonneg _)
  have h := MeasureTheory.integral_mono_ae (hi n) (MeasureTheory.integrable_const (μ := μ n) (ε/2))
    ((hμ n).mono fun x hx => (hn x hx).le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (MeasureTheory.integral_nonneg hnneg)]
  exact lt_of_le_of_lt (by simpa using h) (half_lt_self hε)

end Spriet.Eq12
