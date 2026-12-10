module
public import Eq12.Compression
public import Spriet.OpenCharacterExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical
namespace Spriet.Eq12

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G))
  (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

/-- Actual quotient, with no choice of coset representatives in its type. -/
abbrev Block (U V : Subgroup G) := V ⧸ U.subgroupOf V

include vc uo in
omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem block_finite : Finite (Block U V) := by
  let : CompactSpace V := isCompact_iff_compactSpace.mp vc
  let : DiscreteTopology (Block U V) := QuotientGroup.discreteTopology
    (uo.preimage (continuous_subtype_val (p := fun x => x ∈ V)))
  exact finite_of_compact_of_discrete

def representative (i : Block U V) : V := i.out

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
/-- Inside V, fiber membership is equality of quotient coordinates. -/
theorem fiber_iff (i : Block U V) (x : V) :
    (representative U V i : G)⁻¹ * x ∈ U ↔ i = QuotientGroup.mk x := by
  change (i.out⁻¹ * x ∈ U.subgroupOf V) ↔ _
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']

def position (i : Block U V) : Lp ℂ 2 m :=
  windowHaarPacket m U uc uo (representative U V i) 1

include uc uo in
omit [T2Space G] [SecondCountableTopology G] in
theorem positions_orthonormal (hUV : U ≤ V) : Orthonormal ℂ (position m U V uc uo) := by
  refine ⟨fun i => windowHaarPacket_unit m U uc uo _ 1, ?_⟩
  intro i j hij
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [windowHaarPacket_ae m U uc uo (representative U V i) 1,
    windowHaarPacket_ae m U uc uo (representative U V j) 1] with x hi hj
  change inner ℂ (windowHaarPacket m U uc uo (representative U V i) 1 x)
    (windowHaarPacket m U uc uo (representative U V j) 1 x) = 0
  by_cases h : (representative U V i : G)⁻¹*x ∈ U
  · have hv : x ∈ V := by simpa using V.mul_mem (representative U V i).property (hUV h)
    have hn : (representative U V j : G)⁻¹*x ∉ U := fun k => hij
      (((fiber_iff U V i ⟨x,hv⟩).mp h).trans ((fiber_iff U V j ⟨x,hv⟩).mp k).symm)
    simp [hj,rawPacket,hn]
  · simp [hi,rawPacket,h]

variable [Fintype (Block U V)]

/-- Counting-Hilbert-space isometry taking a delta to the normalized subgroup fiber. -/
def lift (hUV : U ≤ V) : EuclideanSpace ℂ (Block U V) →ₗᵢ[ℂ] Lp ℂ 2 m := by
  let L : EuclideanSpace ℂ (Block U V) →ₗ[ℂ] Lp ℂ 2 m :=
    { toFun := fun w => ∑ i, w i • position m U V uc uo i
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.smul_sum, smul_smul] }
  apply L.isometryOfInner
  intro x y
  change inner ℂ (∑ i, x i • position m U V uc uo i) (∑ i, y i • position m U V uc uo i) = _
  rw [(positions_orthonormal m U V uc uo hUV).inner_sum]
  simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]

omit [T2Space G] [SecondCountableTopology G] in
theorem lift_delta (hUV : U ≤ V) (i : Block U V) :
    lift m U V uc uo hUV (EuclideanSpace.single i 1) = position m U V uc uo i := by
  change ∑ j, (EuclideanSpace.single i (1 : ℂ)) j • position m U V uc uo j = _
  simp [PiLp.single_apply,ite_smul]

include vo uo in
omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] [Fintype (Block U V)] in
/-- A finite character has a continuous ambient extension. -/
theorem character_lift (γ : Block U V →* Circle) :
    ∃ η : G →ₜ* Circle, ∀ x : V, η x = γ (QuotientGroup.mk x) := by
  let : DiscreteTopology (Block U V) := QuotientGroup.discreteTopology
    (uo.preimage (continuous_subtype_val (p := fun x => x ∈ V)))
  let χ : V →ₜ* Circle := ⟨γ.comp (QuotientGroup.mk' _),
    (continuous_of_discreteTopology (f := γ)).comp QuotientGroup.continuous_mk⟩
  exact extend_open_character V vo χ

/-- The finite Fourier column in Haar-ratio normalization. -/
def column (γ : Block U V →* Circle) : EuclideanSpace ℂ (Block U V) :=
  WithLp.toLp 2 (fun i => ((Real.sqrt (m.real U) / Real.sqrt (m.real V) : ℝ) : ℂ) * (γ i : ℂ))

omit [T2Space G] [SecondCountableTopology G] in
theorem lift_column (hUV : U ≤ V) (γ : Block U V →* Circle) (η : G →ₜ* Circle)
    (he : ∀ x : V, η x = γ (QuotientGroup.mk x)) :
    lift m U V uc uo hUV (column m U V γ) = windowHaarPacket m V vc vo 1 η := by
  apply Lp.ext
  let t : ℂ := ((Real.sqrt (m.real U) / Real.sqrt (m.real V) : ℝ) : ℂ)
  let w := fun i : Block U V => (t * (γ i : ℂ)) • position m U V uc uo i
  change (∑ i, w i : Lp ℂ 2 m) =ᵐ[m] _
  have hh (i : Block U V) : (w i : G → ℂ) =ᵐ[m] fun x =>
      (t * (γ i : ℂ)) * (((Real.sqrt (m.real U))⁻¹ : ℝ) * rawPacket U (representative U V i,1) x) := by
    filter_upwards [Lp.coeFn_smul (t * (γ i : ℂ)) (position m U V uc uo i),
      windowHaarPacket_ae m U uc uo (representative U V i) 1] with x hw hp
    change ((t * (γ i : ℂ)) • position m U V uc uo i) x = _
    rw [hw]
    simp only [Pi.smul_apply,smul_eq_mul,position,hp]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ w, ae_all_iff.mpr hh,
    windowHaarPacket_ae m V vc vo 1 η] with x hs hf hx
  rw [hs,hx]
  rw [Finset.sum_apply]
  simp_rw [hf]
  by_cases hv : x ∈ V
  · let z : V := ⟨x,hv⟩
    let i : Block U V := QuotientGroup.mk z
    rw [Finset.sum_eq_single i]
    · have hm := (fiber_iff U V i z).mpr rfl
      change (representative U V i : G)⁻¹*x ∈ U at hm
      have heta : η x = γ i := he z
      simp [rawPacket,hm,hv,heta,t,Complex.ofReal_div,div_eq_mul_inv]
      have hu : 0 < m.real U := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m U uc uo).symm
      have hn : (↑(Real.sqrt (m.real U)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu).ne'
      field_simp
    · intro j _ hji
      have hn : (representative U V j : G)⁻¹*x ∉ U := fun k => hji ((fiber_iff U V j z).mp k)
      simp [rawPacket,hn]
    · simp
  · have hn (i : Block U V) : (representative U V i : G)⁻¹*x ∉ U := fun k =>
      hv (by simpa using V.mul_mem (representative U V i).property (hUV k))
    simp [rawPacket,hn,hv]

include uc uo vc vo in
omit [T2Space G] [SecondCountableTopology G] in
/-- Haar normalizations give precisely the counting Fourier normalization. -/
theorem volume_ratio (hUV : U ≤ V) :
    Real.sqrt (m.real U) / Real.sqrt (m.real V) = (Real.sqrt (Fintype.card (Block U V) : ℝ))⁻¹ := by
  let r := Real.sqrt (m.real U) / Real.sqrt (m.real V)
  have hlim := lift_column m U V uc uo vc vo hUV 1 1 (fun _ => rfl)
  have hn : ‖column m U V 1‖ = 1 := by
    rw [← (lift m U V uc uo hUV).norm_map, hlim, windowHaarPacket_unit]
  have hsq := EuclideanSpace.norm_sq_eq (column m U V 1)
  rw [hn,one_pow] at hsq
  have hr : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hco (i : Block U V) : ‖column m U V 1 i‖ = r := by
    change ‖(r : ℂ) * ((1 : Block U V →* Circle) i : ℂ)‖ = _
    simp [Real.norm_eq_abs,abs_of_nonneg hr]
  simp only [hco,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsq
  let N : ℝ := Fintype.card (Block U V)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hprod : (Real.sqrt N * r)^2 = 1 := by rw [mul_pow, Real.sq_sqrt hN.le]; exact hsq.symm
  have hp : Real.sqrt N * r = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hr) zero_le_one).mp
    simpa using hprod
  change r = (Real.sqrt N)⁻¹
  exact eq_inv_of_mul_eq_one_right hp

/-- Fourier vector with ordinary counting-measure normalization. -/
def fourierVector {F : Type*} [Group F] [Fintype F] (γ : F →* Circle) : EuclideanSpace ℂ F :=
  WithLp.toLp 2 (fun i => (((Real.sqrt (Fintype.card F : ℝ))⁻¹ : ℝ) : ℂ) * (γ i : ℂ))

/-- Counting-measure lower KD mass of an arbitrary finite continuous linear operator. -/
def finiteKD {F : Type*} [Group F] [Fintype F] [DecidableEq F] (B : EuclideanSpace ℂ F →L[ℂ] EuclideanSpace ℂ F)
    (i : F) (γ : F →* Circle) : ℂ :=
  inner ℂ (fourierVector γ) (EuclideanSpace.single i 1) *
    inner ℂ (EuclideanSpace.single i 1) (B (fourierVector γ))

/-- The literal adjoint compression to the quotient. -/
def compress (hUV : U ≤ V) (A : HSOperators m b) :
    EuclideanSpace ℂ (Block U V) →L[ℂ] EuclideanSpace ℂ (Block U V) :=
  let J := (lift m U V uc uo hUV).toContinuousLinearMap
  J.adjoint.comp ((hsUnderlying b A).comp J)

omit [T2Space G] [SecondCountableTopology G] [Fintype (Block U V)] in
theorem modulated_position (hUV : U ≤ V) (i : Block U V) (γ : Block U V →* Circle) (η : G →ₜ* Circle)
    (he : ∀ x : V, η x = γ (QuotientGroup.mk x)) :
    windowHaarPacket m U uc uo (representative U V i) η =
      (γ i : ℂ) • position m U V uc uo i := by
  apply Lp.ext
  filter_upwards [windowHaarPacket_ae m U uc uo (representative U V i) η,
    windowHaarPacket_ae m U uc uo (representative U V i) 1,
    Lp.coeFn_smul (γ i : ℂ) (position m U V uc uo i)] with x hm hp hs
  rw [hm,hs]
  change _ = (γ i : ℂ) * windowHaarPacket m U uc uo (representative U V i) 1 x
  by_cases h : (representative U V i : G)⁻¹*x ∈ U
  · have hv : x ∈ V := by simpa using V.mul_mem (representative U V i).property (hUV h)
    have hc : η x = γ i := (he ⟨x,hv⟩).trans (congrArg γ ((fiber_iff U V i ⟨x,hv⟩).mp h).symm)
    simp [hp,rawPacket,hc,mul_comm]
  · simp [hp,rawPacket,h]

/-- Section 2, identity (3) of the reviewed proof, for every finite quotient character,
every continuous lift with that restriction, and every Hilbert–Schmidt operator. -/
theorem finiteKD_compress (hUV : U ≤ V) (A : HSOperators m b) (i : Block U V)
    (γ : Block U V →* Circle) (η : G →ₜ* Circle) (he : ∀ x : V, η x = γ (QuotientGroup.mk x)) :
    finiteKD (compress m U V uc uo b hUV A) i γ =
      ∫ z in cell U V (representative U V i) η, windowOperatorKD m V vc vo sep b A z ∂m.prod (windowDualMeasure m V vc vo) := by
  have hc : column m U V γ = fourierVector γ := by
    unfold column fourierVector
    rw [volume_ratio m U V uc uo vc vo hUV]
  have hw := lift_column m U V uc uo vc vo hUV γ η he
  rw [hc] at hw
  have h := normalized_probe m U V uc uo vc vo sep b hUV (representative U V i) (representative U V i).property η A
  dsimp only at h
  rw [modulated_position m U V uc uo hUV i γ η he, inner_smul_left] at h
  rw [← h, finiteKD, EuclideanSpace.inner_single_right]
  let J := (lift m U V uc uo hUV).toContinuousLinearMap
  change 1 * conj (fourierVector γ i) * inner ℂ (EuclideanSpace.single i 1)
    (J.adjoint ((hsUnderlying b A) (J (fourierVector γ)))) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change 1 * conj (fourierVector γ i) * inner ℂ (lift m U V uc uo hUV (EuclideanSpace.single i 1))
    ((hsUnderlying b A) (lift m U V uc uo hUV (fourierVector γ))) = _
  rw [lift_delta,hw,← hc]
  change 1 * conj ((↑(Real.sqrt (m.real U) / Real.sqrt (m.real V)) : ℂ) * (γ i : ℂ)) * _ = _
  simp [mul_assoc]

/-- Every entry of the compressed finite KD array is a nonnegative real whenever the
ambient KD density is real and nonnegative almost everywhere. -/
theorem finiteKD_compress_positive (hUV : U ≤ V) (A : HSOperators m b)
    (hA : ∀ᵐ z ∂m.prod (windowDualMeasure m V vc vo),
      0 ≤ (windowOperatorKD m V vc vo sep b A z).re ∧ (windowOperatorKD m V vc vo sep b A z).im = 0)
    (i : Block U V) (γ : Block U V →* Circle) :
    0 ≤ (finiteKD (compress m U V uc uo b hUV A) i γ).re ∧
      (finiteKD (compress m U V uc uo b hUV A) i γ).im = 0 := by
  obtain ⟨η,he⟩ := character_lift U V uo vo γ
  rw [finiteKD_compress m U V uc uo vc vo sep b hUV A i γ η he]
  exact cell_integral_positive _ hA

end Spriet.Eq12
