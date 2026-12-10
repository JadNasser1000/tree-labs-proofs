module
public import Eq12.BlockCone

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate
namespace Spriet.Eq12

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G))
  (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
variable [Fintype (Block U V)]

omit [T2Space G] [SecondCountableTopology G] in
/-- Pointwise fiber model of the counting-space isometry, for arbitrary finite input. -/
theorem lift_position_ae (hUV : U ≤ V) (w : EuclideanSpace ℂ (Block U V)) :
    lift m U V uc uo hUV w =ᵐ[m] fun x =>
      if hx : x ∈ V then (((Real.sqrt (m.real U))⁻¹ : ℝ) : ℂ) * w (QuotientGroup.mk (⟨x,hx⟩ : V)) else 0 := by
  let f (i : Block U V) := w i • position m U V uc uo i
  have hf (i : Block U V) : (f i : G → ℂ) =ᵐ[m] fun x => w i *
      (((Real.sqrt (m.real U))⁻¹ : ℝ) * rawPacket U (representative U V i,1) x) := by
    filter_upwards [Lp.coeFn_smul (w i) (position m U V uc uo i),windowHaarPacket_ae m U uc uo (representative U V i) 1] with x hs he
    change (w i • position m U V uc uo i) x = _
    rw [hs]
    simp only [Pi.smul_apply,smul_eq_mul,position,he]
  change (∑ i, f i : Lp ℂ 2 m) =ᵐ[m] _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f,ae_all_iff.mpr hf] with x he hw
  rw [he,Finset.sum_apply]
  simp_rw [hw]
  split
  · rename_i hx
    let i : Block U V := QuotientGroup.mk (⟨x,hx⟩ : V)
    rw [Finset.sum_eq_single i]
    · have h := (fiber_iff U V i ⟨x,hx⟩).mpr rfl
      change (representative U V i : G)⁻¹*x ∈ U at h
      simp only [rawPacket,h,ite_true,show ((1 : G →ₜ* Circle) x : ℂ) = 1 from rfl,mul_one]
      exact mul_comm _ _
    · intro k _ hk
      have h : (representative U V k : G)⁻¹*x ∉ U := fun h => hk ((fiber_iff U V k ⟨x,hx⟩).mp h)
      simp [rawPacket,h]
    · simp
  · rename_i hx
    have h (i : Block U V) : (representative U V i : G)⁻¹*x ∉ U := fun h =>
      hx (by simpa using V.mul_mem (representative U V i).property (hUV h))
    simp [rawPacket,h]

omit [Fintype (Block U V)] in
/-- Frequency coordinates of each lifted delta using V's fixed Plancherel transform. -/
theorem position_frequency_ae (i : Block U V) :
    windowPlancherel m V vc vo sep (position m U V uc uo i) =ᵐ[windowDualMeasure m V vc vo] fun χ =>
      if χ ∈ dualWindow U then (Real.sqrt (m.real U) : ℂ) * conj (χ (representative U V i) : ℂ) else 0 := by
  let a : G := representative U V i
  let r : ℝ := (Real.sqrt (m.real U))⁻¹
  have hx := windowHaarPacket_ae m U uc uo a 1
  have hi : Integrable (fun x => position m U V uc uo i x) m :=
    ((packet_integrable m U uc uo a 1).const_mul (r : ℂ)).congr hx.symm
  filter_upwards [windowPlancherel_integrable m V vc vo sep (position m U V uc uo i) hi] with χ hχ
  rw [hχ]
  change (∫ x, position m U V uc uo i x * conj (χ x : ℂ) ∂m) = _
  have h := integral_congr_ae (hx.mono (fun x h => congrArg (fun z : ℂ => z * conj (χ x : ℂ)) h))
  change (∫ x, position m U V uc uo i x * conj (χ x : ℂ) ∂m) = ∫ x, ((r : ℂ) * rawPacket U (a,1) x) * conj (χ x : ℂ) ∂m at h
  rw [h]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  change (r : ℂ) * (∫ x, (if a⁻¹*x ∈ U then ((1 : G →ₜ* Circle) x : ℂ) else 0) * conj (χ x : ℂ) ∂m) = _
  rw [packet_fourier_integral m U uo.measurableSet]
  simp only [one_mul,Subgroup.inv_mem_iff,show ((1 : G →ₜ* Circle) a : ℂ) = 1 from rfl]
  by_cases hk : χ ∈ dualWindow U
  · simp only [hk,ite_true]
    have hu : 0 < m.real U := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m U uc uo).symm
    have hm : r * m.real U = Real.sqrt (m.real U) := by
      change (Real.sqrt (m.real U))⁻¹ * m.real U = _
      field_simp [(Real.sqrt_pos.mpr hu).ne']
      nlinarith [Real.sq_sqrt hu.le]
    calc
      _ = ↑(r * m.real U) * conj (χ a : ℂ) := by push_cast; ring
      _ = _ := by rw [hm]
  · simp [hk]

/-- The frequency side of the actual lift has support in U-perpendicular. -/
theorem lift_frequency_ae (hUV : U ≤ V) (w : EuclideanSpace ℂ (Block U V)) :
    windowPlancherel m V vc vo sep (lift m U V uc uo hUV w) =ᵐ[windowDualMeasure m V vc vo] fun χ =>
      if χ ∈ dualWindow U then (Real.sqrt (m.real U) : ℂ) *
        ∑ i : Block U V, w i * conj (χ (representative U V i) : ℂ) else 0 := by
  let D := windowPlancherel m V vc vo sep
  let z (i : Block U V) := w i • D (position m U V uc uo i)
  change D (∑ i, w i • position m U V uc uo i) =ᵐ[_] _
  rw [map_sum]
  simp_rw [map_smul]
  change (∑ i, z i : Lp ℂ 2 _) =ᵐ[_] _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ z,
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (w i) (D (position m U V uc uo i))),
    ae_all_iff.mpr (position_frequency_ae m U V uc uo vc vo sep)] with χ hs hsm he
  rw [hs,Finset.sum_apply]
  change (∑ i, (w i • D (position m U V uc uo i)) χ) = _
  simp_rw [hsm]
  simp only [Pi.smul_apply,smul_eq_mul]
  change (∑ i, w i * (windowPlancherel m V vc vo sep (position m U V uc uo i) χ)) = _
  simp_rw [he]
  by_cases hx : χ ∈ dualWindow U
  · simp only [hx,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp [hx]

/-- Restrict an annihilating ambient frequency to the quotient. -/
def restrictFrequency (χ : G →ₜ* Circle) (hχ : χ ∈ dualWindow U) : Block U V →* Circle :=
  QuotientGroup.lift (U.subgroupOf V) (χ.toMonoidHom.comp V.subtype) (fun x hx => hχ x hx)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    [Fintype (Block U V)] in
theorem restrict_representative (χ : G →ₜ* Circle) (hχ : χ ∈ dualWindow U) (i : Block U V) :
    restrictFrequency U V χ hχ i = χ (representative U V i) := by
  conv_lhs => arg 2; rw [← QuotientGroup.out_eq' i]
  rfl

/-- Counting KD of a rank-one operator in separated position/frequency coordinates. -/
theorem finiteKD_rank {F : Type*} [CommGroup F] [Fintype F] [DecidableEq F]
    (p q : EuclideanSpace ℂ F) (x : F) (γ : F →* Circle) :
    (Fintype.card F : ℂ) * finiteKD (InnerProductSpace.rankOne ℂ p q) x γ =
      conj (γ x : ℂ) * (p x * conj (∑ j, q j * conj (γ j : ℂ))) := by
  let r : ℝ := (Real.sqrt (Fintype.card F : ℝ))⁻¹
  have hv (j : F) : fourierVector γ j = (r : ℂ) * (γ j : ℂ) := rfl
  have hs : (r : ℂ)^2 = (Fintype.card F : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, show r^2 = (Fintype.card F : ℝ)⁻¹ by rw [show r = _ from rfl,inv_pow,Real.sq_sqrt (by positivity)],Complex.ofReal_inv,Complex.ofReal_natCast]
  have hw : inner ℂ q (fourierVector γ) = (r : ℂ) * conj (∑ j, q j * conj (γ j : ℂ)) := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,hv,map_sum,map_mul,Complex.conj_conj,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [finiteKD,EuclideanSpace.inner_single_right,InnerProductSpace.rankOne_apply,inner_smul_right,
    EuclideanSpace.inner_single_left,hw,hv]
  simp only [map_one,one_mul,map_mul,Complex.conj_ofReal]
  calc
    _ = ((Fintype.card F : ℂ) * (r : ℂ)^2) * (conj (γ x : ℂ) * (p x * conj (∑ j, q j * conj (γ j : ℂ)))) := by ring
    _ = _ := by rw [hs,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

/-- Equation (4) on lifted rank-one operators. On the support the KD density equals N
times the finite mass. It vanishes off the full position and frequency support. -/
theorem lifted_rank_symbol (hUV : U ≤ V) (p q : EuclideanSpace ℂ (Block U V)) :
    let J := lift m U V uc uo hUV
    windowOperatorKD m V vc vo sep b (kernelToHS b (rankKernel (J p) (J q))) =ᵐ[m.prod (windowDualMeasure m V vc vo)]
      fun z => if hx : z.1 ∈ V then if hχ : z.2 ∈ dualWindow U then
        (Fintype.card (Block U V) : ℂ) * finiteKD (InnerProductSpace.rankOne ℂ p q)
          (QuotientGroup.mk (⟨z.1,hx⟩ : V)) (restrictFrequency U V z.2 hχ) else 0 else 0 := by
  intro J
  let n := windowDualMeasure m V vc vo
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m V vc vo
  filter_upwards [windowKD_rankOne m V vc vo sep b (J p) (J q),
    (Measure.quasiMeasurePreserving_fst (μ := m) (ν := n)).ae (lift_position_ae m U V uc uo hUV p),
    (Measure.quasiMeasurePreserving_snd (μ := m) (ν := n)).ae (lift_frequency_ae m U V uc uo vc vo sep hUV q)]
      with z hD hx hχ
  rw [hD]
  change conj (z.2 z.1 : ℂ) * (lift m U V uc uo hUV p z.1 * conj (windowPlancherel m V vc vo sep (lift m U V uc uo hUV q) z.2)) = _
  rw [hx,hχ]
  by_cases hv : z.1 ∈ V
  · by_cases hk : z.2 ∈ dualWindow U
    · simp only [hv,hk,dite_true,ite_true,finiteKD_rank,map_mul,Complex.conj_ofReal]
      have he (i : Block U V) := restrict_representative U V z.2 hk i
      simp_rw [he]
      have hrep : z.2 (representative U V (QuotientGroup.mk (⟨z.1,hv⟩ : V))) = z.2 z.1 :=
        (he _).symm
      rw [hrep]
      have hu : 0 < m.real U := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m U uc uo).symm
      have hs : (Real.sqrt (m.real U) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu).ne'
      push_cast
      field_simp
    · simp [hv,hk]
  · simp [hv]

/-- A finite pure KD-positive state lifts to an actual unit rank-one ambient
KD-positive projector for the same calibrated transform used by compression. -/
theorem lift_pure_positive (hUV : U ≤ V) (p : EuclideanSpace ℂ (Block U V)) (hu : ‖p‖ = 1)
    (hp : ∀ i γ, 0 ≤ (finiteKD (InnerProductSpace.rankOne ℂ p p) i γ).re ∧
      (finiteKD (InnerProductSpace.rankOne ℂ p p) i γ).im = 0) :
    let J := lift m U V uc uo hUV
    let D := windowOperatorKD m V vc vo sep b (kernelToHS b (rankKernel (J p) (J p)))
    ‖J p‖ = 1 ∧ ∀ᵐ z ∂m.prod (windowDualMeasure m V vc vo), 0 ≤ (D z).re ∧ (D z).im = 0 := by
  intro J D
  refine ⟨J.norm_map p |>.trans hu, ?_⟩
  filter_upwards [lifted_rank_symbol m U V uc uo vc vo sep b hUV p p] with z hz
  change D z = _ at hz
  rw [hz]
  split
  · split
    · rename_i hk
      have h := hp (QuotientGroup.mk (⟨z.1,by assumption⟩ : V)) (restrictFrequency U V z.2 hk)
      simpa [Complex.mul_re,Complex.mul_im,h.2] using
        (mul_nonneg (Nat.cast_nonneg (Fintype.card (Block U V)) : (0 : ℝ) ≤ _) h.1)
    · simp
  · simp

end Spriet.Eq12
