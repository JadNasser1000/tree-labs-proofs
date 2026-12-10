module
public import Global.SectorCone
public import Global.Cofinal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Classical
namespace Spriet.Global
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A finite positive combination of unit rank-one projectors of the given class and exact mass. -/
def finiteAtoms (good : E → Prop) (mass : ℝ) (T : E →L[ℂ] E) : Prop :=
  ∃ (K : Type u) (_ : Fintype K) (w : K → ℝ) (v : K → E),
    (∀ k, 0 ≤ w k) ∧ (∀ k, ‖v k‖ = 1) ∧ (∀ k, good (v k)) ∧
    (∑ k, w k) = mass ∧ T = ∑ k, w k • rankOne ℂ (v k) (v k)

omit [CompleteSpace E] in
theorem weighted_atom (r : ℝ) (hr : 0 ≤ r) (x : E) :
    rankOne ℂ ((Real.sqrt r : ℂ) • x) ((Real.sqrt r : ℂ) • x) = r • rankOne ℂ x x := by
  change _ = (r : ℂ) • rankOne ℂ x x
  ext y
  simp only [rankOne_apply,inner_smul_left,Complex.conj_ofReal,smul_apply,smul_smul]
  change (_ * _) • x = ((r : ℂ) * inner ℂ x y) • x
  congr 1
  rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt hr]

omit [CompleteSpace E] in
theorem finite_atoms_trace {B : Type*} (b : HilbertBasis B ℂ E) {good : E → Prop} {t : ℝ} {T : E →L[ℂ] E}
    (h : finiteAtoms good t T) :
    T.IsPositive ∧ HasSum (fun k => (inner ℂ (b k) (T (b k))).re) t := by
  obtain ⟨K,_,w,v,hw,hv,_,rfl,rfl⟩ := h
  let x := fun k => (Real.sqrt (w k) : ℂ) • v k
  have hx (k : K) : ‖x k‖^2 = w k := by
    simp only [x,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hv,mul_one,Real.sq_sqrt (hw k)]
  have hr := hasSum_fintype (fun k => rankOne ℂ (x k) (x k))
  have eq (k : K) : rankOne ℂ (x k) (x k) = w k • rankOne ℂ (v k) (v k) := weighted_atom _ (hw k) _
  have hr' : HasSum (fun k => rankOne ℂ (x k) (x k)) (∑ k, w k • rankOne ℂ (v k) (v k)) := by
    simpa only [eq] using hr
  have ht := trace_series x (hasSum_fintype _).summable _ hr' b
  rw [tsum_fintype] at ht
  simp only [hx] at ht
  exact ⟨positive_of_series _ hr',ht⟩

omit [CompleteSpace E] in
theorem atoms_zero (good : E → Prop) : finiteAtoms good 0 0 := by
  refine ⟨PEmpty,inferInstance,fun i => i.elim,fun i => i.elim,fun i => i.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩

omit [CompleteSpace E] in
theorem atoms_one {good : E → Prop} (w : ℝ) (hw : 0 ≤ w) (v : E) (hv : ‖v‖ = 1) (hg : good v) :
    finiteAtoms good w (w • rankOne ℂ v v) :=
  ⟨PUnit,inferInstance,fun _ => w,fun _ => v,fun _ => hw,fun _ => hv,fun _ => hg,by simp,by simp⟩

omit [CompleteSpace E] in
theorem atoms_add {good : E → Prop} {s t : ℝ} {A C : E →L[ℂ] E} (h : finiteAtoms good s A) (k : finiteAtoms good t C) :
    finiteAtoms good (s+t) (A+C) := by
  obtain ⟨I,_,a,v,ha,hv,hP,rfl,rfl⟩ := h
  obtain ⟨J,_,b,w,hb,hw,hQ,rfl,rfl⟩ := k
  exact ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim v w,Sum.rec ha hb,Sum.rec hv hw,Sum.rec hP hQ,
    by simp [Fintype.sum_sum_type],by simp [Fintype.sum_sum_type]⟩

omit [CompleteSpace E] in
theorem atoms_finset {I : Type*} {good : E → Prop} (t : I → ℝ) (T : I → E →L[ℂ] E)
    (h : ∀ i, finiteAtoms good (t i) (T i)) (s : Finset I) :
    finiteAtoms good (∑ i ∈ s, t i) (∑ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => simpa using atoms_zero good
  | insert i s hnot ih => simpa only [Finset.sum_insert hnot] using atoms_add (h i) ih

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G)) (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
variable {N : Type*} [Countable N] (b : HilbertBasis N ℂ (Lp ℂ 2 m)) [Fintype (Eq12.Block U V)]

def pureClass (v : Lp ℂ 2 m) := kdPositive m V vc vo sep b (kernelToHS b (rankKernel v v))

include uc uo in
/-- Every finite sector cutoff, including the empty cutoff, can be filled to trace one by
a specified pure packet. The resulting genuine finite convex combinations converge in nuclear norm. -/
theorem normalized_mixtures (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
    IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H)
    (hUV : U ≤ V) (μ : Measure (acting U V)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (A : HSOperators m b) (ha : (hsUnderlying b A).IsPositive) (hA : kdPositive m V vc vo sep b A)
    (ht : HasSum (fun k => (inner ℂ (b k) (hsUnderlying b A (b k))).re) 1) :
    let P := haarAverage (fun k : acting U V => weyl m k.1 k.2) μ (hsUnderlying b A)
    ∃ T : Finset (sectors U V) → Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m,
      (∀ s, finiteAtoms (pureClass m V vc vo sep b) 1 (T s)) ∧
      Tendsto T atTop (𝓝 P) ∧ Tendsto (fun s => Eq12.nuclearNorm (P - T s)) atTop (𝓝 0) := by
  intro P
  let C := corner (sectorLift m U V uc uo hUV) (hsUnderlying b A)
  let t := fun i => diagonalTrace b (C i)
  let good := pureClass m V vc vo sep b
  have hi (i : sectors U V) : finiteAtoms good (t i) (C i) := by
    obtain ⟨K,hK,w,v,hw,hv,hp,he⟩ := translated_corner_cone m U V uc uo vc vo sep b chain hUV A ha hA i
    have h : finiteAtoms good (∑ k, w k) (C i) := ⟨K,hK,w,v,hw,hv,hp,rfl,he⟩
    have heq : t i = ∑ k, w k := (finite_atoms_trace b h).2.tsum_eq
    rw [heq]
    exact h
  have hn (i : sectors U V) : 0 ≤ t i := by
    obtain ⟨K,_,w,_,hw,_,_,hw',_⟩ := hi i
    rw [← hw']
    exact Finset.sum_nonneg fun k _ => hw k
  obtain ⟨hcs,_,hP,hpt,hms⟩ := weyl_pinching m U V uc uo vo hUV sep b μ (hsUnderlying b A) ha ht
  change HasSum t 1 at hms
  change HasSum C P at hcs
  let v := windowHaarPacket m V vc vo 1 1
  have hv : ‖v‖ = 1 := windowHaarPacket_unit m V vc vo 1 1
  have hg : good v := by
    filter_upwards [windowHaarPacket_symbol m V vc vo sep b 1 1] with z hz
    change 0 ≤ (windowOperatorKD m V vc vo sep b (kernelToHS b (rankKernel v v)) z).re ∧ _ = 0
    rw [show windowOperatorKD m V vc vo sep b (kernelToHS b (rankKernel v v)) z = _ from hz]
    split <;> simp
  let d (s : Finset (sectors U V)) := 1 - ∑ i ∈ s, t i
  have hd (s : Finset (sectors U V)) : 0 ≤ d s := sub_nonneg.mpr (hms.tsum_eq ▸ hms.summable.sum_le_tsum s (fun i _ => hn i))
  let T (s : Finset (sectors U V)) := (∑ i ∈ s, C i) + d s • rankOne ℂ v v
  have hT (s : Finset (sectors U V)) : finiteAtoms good 1 (T s) := by
    have h := atoms_add (atoms_finset t C hi s) (atoms_one (d s) (hd s) v hv hg)
    have hm : (∑ i ∈ s, t i) + d s = 1 := add_sub_cancel _ _
    rw [hm] at h
    exact h
  have hlim : Tendsto d atTop (𝓝 0) := by
    have ht' : Tendsto (fun s : Finset (sectors U V) => ∑ i ∈ s, t i) atTop (𝓝 1) := hms
    exact sub_self (1 : ℝ) ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub ht'
  have hop : Tendsto T atTop (𝓝 P) := by
    have ht' : Tendsto (fun s : Finset (sectors U V) => ∑ i ∈ s, C i) atTop (𝓝 P) := hcs
    have h := ht'.add (hlim.smul_const (rankOne ℂ v v))
    rw [zero_smul,add_zero] at h
    exact h
  exact ⟨T,hT,hop,positive_trace_norm_upgrade b T P (fun s => (finite_atoms_trace b (hT s)).1)
    hP (fun s => (finite_atoms_trace b (hT s)).2) hpt hop⟩

end Spriet.Global
