module
public import Global.Weyl

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal
namespace Spriet.Global
open Eq12

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G)) (vo : IsOpen (V : Set G))
  [Fintype (Block U V)] (hUV : U ≤ V)

omit [T2Space G] [SecondCountableTopology G] in
theorem sector_covers_packet (a : G) (χ : G →ₜ* Circle) :
    ∃ (i : sectors U V) (v : EuclideanSpace ℂ (Block U V)), sectorLift m U V uc uo hUV i v =ᵐ[m] rawPacket U (a,χ) := by
  let i : sectors U V := (QuotientGroup.mk a,QuotientGroup.mk χ)
  let q := i.1.out
  let β := i.2.out
  have ha : q⁻¹*a ∈ V := QuotientGroup.eq.mp (QuotientGroup.out_eq' i.1)
  have hβ : β⁻¹*χ ∈ dualWindow U := QuotientGroup.eq.mp (QuotientGroup.out_eq' i.2)
  let z : V := ⟨q⁻¹*a,ha⟩
  let r : Block U V := QuotientGroup.mk z
  let c := q * (representative U V r : G)
  have hca : c⁻¹*a ∈ U := by simpa only [c,mul_inv_rev,mul_assoc] using (fiber_iff U V r z).mpr rfl
  let k : ℂ := (Real.sqrt (m.real U) : ℂ) * ((β a)⁻¹ * χ a : Circle)
  let e := EuclideanSpace.single r (1 : ℂ)
  refine ⟨i,k • e,?_⟩
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul k (sectorLift m U V uc uo hUV i e),lift_delta_ae m U V uc uo hUV i r] with x hs hx
  rw [hs]
  change k * sectorLift m U V uc uo hUV i e x = _
  rw [show sectorLift m U V uc uo hUV i e x = _ from hx]
  change k * (if c⁻¹*x ∈ U then _ else 0) = _
  have mem : c⁻¹*x ∈ U ↔ a⁻¹*x ∈ U := by simpa only [mul_assoc,mul_inv_cancel_left] using U.mul_mem_cancel_left (y := a⁻¹*x) hca
  by_cases h : a⁻¹*x ∈ U
  · have hr : (β⁻¹*χ) x = (β⁻¹*χ) a := by
      have ht := hβ (a⁻¹*x) h
      rw [map_mul,map_inv,inv_mul_eq_one] at ht
      exact ht.symm
    change (β x)⁻¹ * χ x = (β a)⁻¹ * χ a at hr
    have hphase : (((β a)⁻¹ * χ a : Circle) : ℂ) * (β x : ℂ) = (χ x : ℂ) := by
      rw [← Circle.coe_mul,← hr,mul_right_comm,inv_mul_cancel,one_mul]
    have hv : 0 < m.real U := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m U uc uo).symm
    have hn : (Real.sqrt (m.real U) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hv).ne'
    simp only [rawPacket,mem,h,ite_true,k,Complex.ofReal_inv]
    change (_ * _) * (_ * (β x : ℂ)) = _
    calc
      _ = (↑(Real.sqrt (m.real U)) * (↑(Real.sqrt (m.real U)) : ℂ)⁻¹) * ((((β a)⁻¹ * χ a : Circle) : ℂ) * (β x : ℂ)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn,hphase,one_mul]
  · simp [mem,h,rawPacket]

include vo in
/-- Every sector is an actual translated compact-open quotient lift, and their
orthogonal Hilbert sum exhausts all position L². -/
theorem sector_resolution (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y) :
    IsHilbertSum ℂ (fun _ : sectors U V => EuclideanSpace ℂ (Block U V)) (sectorLift m U V uc uo hUV) := by
  apply IsHilbertSum.mk (sectors_orthogonal m U V uc uo vo hUV)
  let S := ⨆ i, LinearMap.range (sectorLift m U V uc uo hUV i).toLinearMap
  have hd := dense_of_packet_range m U uc uo (MonoidHom.id _) S.subtype (open_window_separates V vo sep) (by
    intro a χ
    obtain ⟨i,v,hv⟩ := sector_covers_packet m U V uc uo hUV a χ
    exact ⟨⟨_,Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self (sectorLift m U V uc uo hUV i).toLinearMap v)⟩,hv⟩)
  change ⊤ ≤ S.topologicalClosure
  apply eq_top_iff.mp
  apply Submodule.dense_iff_topologicalClosure_eq_top.mp
  have ht : Set.range S.subtype = (S : Set (Lp ℂ 2 m)) := by ext x; exact ⟨fun ⟨v,h⟩ => h ▸ v.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [← ht]
  exact hd

section abstract
variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : I → F →ₗᵢ[ℂ] E) (hJ : IsHilbertSum ℂ (fun _ => F) J)

def blockP (i : I) : E →L[ℂ] E := (J i).toContinuousLinearMap.comp (J i).toContinuousLinearMap.adjoint

include hJ in
theorem block_coord (i : I) (x : E) : (J i).toContinuousLinearMap.adjoint x = hJ.linearIsometryEquiv x i := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,← lp.inner_single_left (𝕜 := ℂ) i y (hJ.linearIsometryEquiv x),
    ← hJ.linearIsometryEquiv.symm.inner_map_map,hJ.linearIsometryEquiv_symm_apply_single,LinearIsometryEquiv.symm_apply_apply]
  rfl

include hJ in
theorem block_strong_sum (x : E) : HasSum (fun i => blockP J i x) x := by
  have h := hJ.hasSum_linearIsometryEquiv_symm (hJ.linearIsometryEquiv x)
  simpa only [blockP,ContinuousLinearMap.comp_apply,block_coord J hJ,LinearIsometry.coe_toContinuousLinearMap,LinearIsometryEquiv.symm_apply_apply] using h

include hJ in
theorem block_energy (x : E) : HasSum (fun i => ‖blockP J i x‖^2) (‖x‖^2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (hJ.linearIsometryEquiv x)
  simpa only [blockP,ContinuousLinearMap.comp_apply,block_coord J hJ,LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map,ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using h

theorem block_selfAdjoint (i : I) : (blockP J i).adjoint = blockP J i := by simp [blockP]

end abstract
end Spriet.Global
