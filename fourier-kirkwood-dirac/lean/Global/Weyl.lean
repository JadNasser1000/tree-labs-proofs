module
public import Eq12.LiftedBlock
public import Eq12.NuclearPassage

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate
namespace Spriet.Global
open Eq12

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]
/-- Modulation after translation on the actual position Hilbert space. -/
def weyl (a : G) (β : G →ₜ* Circle) : Lp ℂ 2 m →ₗᵢ[ℂ] Lp ℂ 2 m :=
  (phaseUnitary m β (continuous_subtype_val.comp β.continuous).measurable).toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ ℂ (a⁻¹ * ·) (measurePreserving_mul_left m a⁻¹))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem weyl_ae (a : G) (β : G →ₜ* Circle) (f : Lp ℂ 2 m) :
    weyl m a β f =ᵐ[m] fun x => (β x : ℂ) * f (a⁻¹*x) := by
  let T := Lp.compMeasurePreserving (a⁻¹ * ·) (measurePreserving_mul_left m a⁻¹) f
  filter_upwards [phaseUnitary_ae m β (continuous_subtype_val.comp β.continuous).measurable T,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left m a⁻¹)] with x hp ht
  change phaseUnitary m β (continuous_subtype_val.comp β.continuous).measurable T x = _
  rw [hp]
  rw [show T x = _ from ht]
  rfl

abbrev sectors (U V : Subgroup G) := (G ⧸ V) × ((G →ₜ* Circle) ⧸ dualWindow U)
abbrev acting (U V : Subgroup G) := U × dualWindow V

variable (U V : Subgroup G) (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G))
  (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  [Fintype (Block U V)] (hUV : U ≤ V)

/-- A translated and modulated copy of the actual centered quotient isometry. -/
def sectorLift (i : sectors U V) :=
  (weyl m i.1.out i.2.out).comp (lift m U V uc uo hUV)

omit [T2Space G] [SecondCountableTopology G] in
theorem lift_delta_ae (i : sectors U V) (r : Block U V) :
    sectorLift m U V uc uo hUV i (EuclideanSpace.single r 1) =ᵐ[m] fun x =>
    if (i.1.out * (representative U V r : G))⁻¹*x ∈ U then
      (((Real.sqrt (m.real U))⁻¹ : ℝ) : ℂ) * (i.2.out x : ℂ) else 0 := by
  let a := i.1.out
  let β := i.2.out
  let c : G := representative U V r
  change weyl m a β (lift m U V uc uo hUV (EuclideanSpace.single r 1)) =ᵐ[m] _
  rw [lift_delta]
  filter_upwards [weyl_ae m a β (position m U V uc uo r),
    (measurePreserving_mul_left m a⁻¹).quasiMeasurePreserving.ae (windowHaarPacket_ae m U uc uo c 1)] with x hx hp
  change position m U V uc uo r (a⁻¹*x) = _ at hp
  rw [hx,hp]
  change _ = if (a*c)⁻¹*x ∈ U then _ else _
  by_cases h : c⁻¹*(a⁻¹*x) ∈ U <;> simp [rawPacket,mul_inv_rev,mul_assoc,h,β,mul_comm (i.2.out x : ℂ)]

/-- Actual character of the compact Weyl subgroup on a sector. -/
def weight (i : sectors U V) : acting U V →ₜ* Circle where
  toFun h := (h.2 : G →ₜ* Circle) i.1.out * (i.2.out (h.1 : G))⁻¹
  map_one' := by simp
  map_mul' := by intro a b; change (_ * _) * (i.2.out (_ * _))⁻¹ = _; rw [map_mul,mul_inv_rev]; ac_rfl
  continuous_toFun := ((continuous_eval_const _).comp (continuous_subtype_val.comp continuous_snd)).mul
    ((i.2.out.continuous.comp (continuous_subtype_val.comp continuous_fst)).inv)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] [Fintype (Block U V)] in
include vo in
theorem weight_injective : Function.Injective (weight U V) := by
  intro i j he
  apply Prod.ext
  · rw [← QuotientGroup.out_eq' i.1,← QuotientGroup.out_eq' j.1,QuotientGroup.eq]
    apply (open_double_annihilator V vo _).mp
    intro ζ hζ
    have ht := DFunLike.congr_fun he ((1,⟨ζ,hζ⟩) : acting U V)
    change ζ i.1.out * (i.2.out 1)⁻¹ = ζ j.1.out * (j.2.out 1)⁻¹ at ht
    simp only [map_one,inv_one,mul_one] at ht
    simp [ht]
  · rw [← QuotientGroup.out_eq' i.2,← QuotientGroup.out_eq' j.2,QuotientGroup.eq]
    intro s hs
    have ht := DFunLike.congr_fun he ((⟨s,hs⟩,1) : acting U V)
    change 1 * (i.2.out s)⁻¹ = 1 * (j.2.out s)⁻¹ at ht
    simp only [one_mul,inv_inj] at ht
    change (i.2.out s)⁻¹ * j.2.out s = 1
    simp [ht]

omit [T2Space G] [SecondCountableTopology G] in
theorem delta_eigen (i : sectors U V) (r : Block U V) (h : acting U V) :
    let e := sectorLift m U V uc uo hUV i (EuclideanSpace.single r 1)
    weyl m h.1 h.2 e = (weight U V i h : ℂ) • e := by
  intro e
  let s : G := h.1
  let ζ : G →ₜ* Circle := h.2
  let a := i.1.out
  let β := i.2.out
  let c : G := a * representative U V r
  have he := lift_delta_ae m U V uc uo hUV i r
  apply Lp.ext
  filter_upwards [weyl_ae m s ζ e, he,(measurePreserving_mul_left m s⁻¹).quasiMeasurePreserving.ae he,
    Lp.coeFn_smul (weight U V i h : ℂ) e] with x hw hx ht hm
  change e x = _ at hx
  change e (s⁻¹*x) = _ at ht
  change weyl m s ζ e x = _
  rw [hw,ht,hm]
  change _ = (weight U V i h : ℂ) * e x
  rw [hx]
  change (ζ x : ℂ) * (if c⁻¹*(s⁻¹*x) ∈ U then _ else 0) =
    ((ζ a * (β s)⁻¹ : Circle) : ℂ) * (if c⁻¹*x ∈ U then _ else 0)
  have mem : c⁻¹*(s⁻¹*x) ∈ U ↔ c⁻¹*x ∈ U := by
    rw [mul_left_comm, U.mul_mem_cancel_left (U.inv_mem h.1.property)]
  by_cases k : c⁻¹*x ∈ U
  · have hz : ζ (c⁻¹*x) = 1 := h.2.property _ (hUV k)
    have hzr : ζ (representative U V r) = 1 := h.2.property _ (representative U V r).property
    have hc : ζ x = ζ a := by
      have hx' := congrArg (fun z : Circle => ζ c * z) hz
      simpa [c,map_mul,hzr] using hx'
    simp only [mem,k,ite_true,hc,map_mul,map_inv,Circle.coe_mul]
    ring
  · simp [mem,k]

omit [T2Space G] [SecondCountableTopology G] in
theorem sector_eigen (i : sectors U V) (w : EuclideanSpace ℂ (Block U V)) (h : acting U V) :
    weyl m h.1 h.2 (sectorLift m U V uc uo hUV i w) = (weight U V i h : ℂ) • sectorLift m U V uc uo hUV i w := by
  rw [← delta_expansion w]
  simp only [map_sum,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [delta_eigen,smul_comm]

include vo in
omit [T2Space G] [SecondCountableTopology G] in
theorem sectors_orthogonal :
    OrthogonalFamily ℂ (fun _ : sectors U V => EuclideanSpace ℂ (Block U V)) (sectorLift m U V uc uo hUV) := by
  intro i j hij x y
  have hn := (weight_injective U V vo).ne hij
  obtain ⟨h,hh⟩ := DFunLike.ne_iff.mp hn
  let R := weyl m (h.1 : G) (h.2 : G →ₜ* Circle)
  have he := R.inner_map_map (sectorLift m U V uc uo hUV i x) (sectorLift m U V uc uo hUV j y)
  change inner ℂ (weyl m _ _ _) (weyl m _ _ _) = _ at he
  rw [sector_eigen,sector_eigen,inner_smul_left,inner_smul_right,← mul_assoc] at he
  by_contra hzero
  have eq := (mul_eq_right₀ hzero).mp he
  rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul] at eq
  have hh' : (weight U V i h)⁻¹ * weight U V j h = 1 := Subtype.ext eq
  exact hh (inv_mul_eq_one.mp hh')

end Spriet.Global
