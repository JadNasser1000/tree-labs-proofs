module
public import Converse.Transfer
public import Converse.Klein
public import Converse.KleinCharacters
@[expose] public section

noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped Classical ComplexConjugate ComplexOrder
namespace Spriet.Converse.Klein
open Eq12 Compact12

variable {F : Type*} [CommGroup F] [Fintype F] [DecidableEq F]

/-- Matrix entries in the position basis enumerated by e. -/
def coords (e : I ≃ F) : FinOp F →ₗ[ℝ] Mat where
  toFun B i j := (B (EuclideanSpace.single (e j) 1)) (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem agree (e : I ≃ F) (B : FinOp F) (γ : F →* Circle) (k : I)
    (col : ∀ j, (γ (e j) : ℂ) = (H j k : ℂ)) (i : I) :
    finiteKD B (e i) γ = kd (coords e B) i k := by
  have hc : Fintype.card F = 4 := (Fintype.card_congr e).symm
  have val (j : I) : fourierVector γ (e j) = (H j k : ℂ) / 2 := by
    change (((Real.sqrt (Fintype.card F : ℝ))⁻¹ : ℝ) : ℂ) * (γ (e j) : ℂ) = _
    rw [hc,col]
    have s4 : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [s4]; ring
  have expn := congrArg B (delta_expansion (fourierVector γ))
  rw [map_sum,← e.sum_comp] at expn
  have hv : inner ℂ (EuclideanSpace.single (e i) 1) (B (fourierVector γ)) =
      ∑ j, (H j k : ℂ) / 2 * coords e B i j := by
    rw [← expn,inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_smul,inner_smul_right,EuclideanSpace.inner_single_left,val,map_one,one_mul]
    rfl
  rw [finiteKD,hv,EuclideanSpace.inner_single_right,val]
  simp [kd,Fin.sum_univ_four,map_ofNat]
  ring

private def indexedState (e : I ≃ F) : FinOp F :=
  (rho.submatrix e.symm e.symm).toEuclideanLin.toContinuousLinearMap

omit [CommGroup F] in
private theorem coords_state (e : I ≃ F) : coords e (indexedState e) = rho := by
  ext i j : 1
  change ((rho.submatrix e.symm e.symm).mulVec (Pi.single (e j) (1 : ℂ))) (e i) = rho i j
  simp [Matrix.mulVec_single,Matrix.submatrix_apply]

omit [CommGroup F] in
private theorem indexed_trace (e : I ≃ F) :
    LinearMap.trace ℂ _ (indexedState e).toLinearMap = 1 := by
  change LinearMap.trace ℂ _ ((rho.submatrix e.symm e.symm).toEuclideanLin) = 1
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  change (∑ x, rho (e.symm x) (e.symm x)) = 1
  rw [← e.sum_comp]
  simpa only [Equiv.symm_apply_apply,Matrix.trace,Matrix.diag] using rho_trace

private def indexEnum (t : F ≃* Bits) := enum.trans t.toEquiv.symm

omit [Fintype F] [DecidableEq F] in
private theorem chars (t : F ≃* Bits) (γ : F →* Circle) :
    ∃ k, ∀ i, (γ (indexEnum t i) : ℂ) = (H i k : ℂ) := by
  obtain ⟨k,h⟩ := every_character (γ.comp t.symm.toMonoidHom)
  exact ⟨k,fun i => (congrArg (fun f : Bits →* Circle => (f (enum i) : ℂ)) h).trans (character_column i k)⟩

private theorem indexed_density (t : F ≃* Bits) : indexedState (indexEnum t) ∈ finiteStates := by
  let e := indexEnum t
  refine ⟨?_,indexed_trace _,?_⟩
  · apply (LinearMap.isPositive_toContinuousLinearMap_iff _).mpr
    exact
      (Matrix.isPositive_toEuclideanLin_iff.mpr (rho_psd.submatrix e.symm))
  · intro x γ
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨k,hk⟩ := chars t γ
    rw [agree e _ γ k hk i,coords_state]
    exact rho_kd i k

omit [CommGroup F] in
private theorem coords_rank (e : I ≃ F) (v : EuclideanSpace ℂ F) :
    coords e (rankOne ℂ v v) = proj (fun i => v (e i)) := by
  ext i j : 1
  change (inner ℂ v (EuclideanSpace.single (e j) 1) • v) (e i) = _
  simp [EuclideanSpace.inner_single_right,proj,mul_comm]

private def mass (A : Mat) : ℝ := ∑ i, (A i i).re
private def centered (e : I ≃ F) : FinOp F →L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (FinOp F) := Module.Finite.trans ℂ _
  exact LinearMap.toContinuousLinearMap
    ((scoreLinear - (9 : ℝ) • (show Mat →ₗ[ℝ] ℝ from
      { toFun := mass
        map_add' := fun A B => by simp [mass,Matrix.add_apply,Finset.sum_add_distrib]
        map_smul' := fun c A => by simp [mass,Matrix.smul_apply,Finset.mul_sum] })).comp (coords e))

private theorem unit_bound (t : F ≃* Bits) (v : EuclideanSpace ℂ F) (hv : ‖v‖ = 1)
    (hq : ∀ i γ, 0 ≤ (finiteKD (rankOne ℂ v v) i γ).re ∧ (finiteKD (rankOne ℂ v v) i γ).im = 0) :
    centered (indexEnum t) (rankOne ℂ v v) ≤ 0 := by
  let e := indexEnum t
  let z := fun i => v (e i)
  have norm1 : ∑ i, ‖z i‖^2 = 1 := by
    calc
      _ = ∑ j, ‖v j‖^2 := e.sum_comp _
      _ = 1 := by rw [← EuclideanSpace.norm_sq_eq,hv,one_pow]
  have hp : proj z ∈ Pure := by
    refine ⟨z,norm1,rfl,?_⟩
    intro i k
    let γ := (character k).comp t.toMonoidHom
    have h (j : I) : (γ (e j) : ℂ) = (H j k : ℂ) := by simpa [γ,e,indexEnum] using character_column j k
    have hk := hq (e i) γ
    rwa [agree e _ γ k h i,coords_rank] at hk
  have hm : mass (proj z) = 1 := by simpa [mass,proj,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow] using norm1
  change score (coords e (rankOne ℂ v v)) - 9 * mass (coords e (rankOne ℂ v v)) ≤ 0
  rw [coords_rank,show mass (proj (fun i => v (e i))) = 1 from hm,mul_one]
  exact sub_nonpos.mpr (pure_score hp)

private theorem cone_bound (t : F ≃* Bits) (v : EuclideanSpace ℂ F)
    (hq : ∀ i γ, 0 ≤ (finiteKD (rankOne ℂ v v) i γ).re ∧ (finiteKD (rankOne ℂ v v) i γ).im = 0) :
    centered (indexEnum t) (rankOne ℂ v v) ≤ 0 := by
  by_cases hz : v = 0
  · simp [hz]
  let c := ‖v‖⁻¹
  let w := (c : ℂ) • v
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hw : ‖w‖ = 1 := by simp [w,c,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he : rankOne ℂ w w = (c^2) • rankOne ℂ v v := by
    simpa only [Real.sqrt_sq hc.le] using Global.weighted_atom (c^2) (sq_nonneg _) v
  have hwQ (i) (γ : F →* Circle) : 0 ≤ (finiteKD (rankOne ℂ w w) i γ).re ∧ (finiteKD (rankOne ℂ w w) i γ).im = 0 := by
    have scale : finiteKD (rankOne ℂ w w) i γ = ((c^2 : ℝ) : ℂ) * finiteKD (rankOne ℂ v v) i γ := by
      rw [he]
      exact (by simpa only [Fintype.sum_unique] using
        finiteKD_sum (fun _ : Unit => c^2) (fun _ => rankOne ℂ v v) i γ)
    rw [scale]
    obtain ⟨hr,hi⟩ := hq i γ
    simpa only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hi,zero_mul,
      mul_zero,sub_zero,add_zero,and_true] using mul_nonneg (sq_nonneg c) hr
  have h := unit_bound t w hw hwQ
  rw [he,map_smul,smul_eq_mul] at h
  exact nonpos_of_mul_nonpos_right h (sq_pos_of_pos hc)

theorem klein_block_certificate (t : F ≃* Bits) :
    ∃ B ∈ finiteStates (F := F), ∃ L : FinOp F →L[ℝ] ℝ, 0 < L B ∧
      ∀ v : EuclideanSpace ℂ F,
        (∀ i γ, 0 ≤ (finiteKD (rankOne ℂ v v) i γ).re ∧ (finiteKD (rankOne ℂ v v) i γ).im = 0) →
        L (rankOne ℂ v v) ≤ 0 := by
  let e := indexEnum t
  refine ⟨indexedState e,indexed_density t,centered e,?_,cone_bound t⟩
  change 0 < score (coords e (indexedState e)) - 9 * mass (coords e (indexedState e))
  rw [coords_state,rho_score]
  have h : mass rho = 1 := by simpa [mass,Matrix.trace,Matrix.diag,Complex.re_sum] using congrArg Complex.re rho_trace
  rw [h]
  norm_num

end Spriet.Converse.Klein
