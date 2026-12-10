import Telescoping

namespace ModularTwelve
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

private noncomputable def cap (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => sSup (shiftJacobian α ((n:ℝ)+1) '' Ioc (0:ℝ) 1)

private theorem cap_facts {α : ℝ} (ha : 100≤α) :
    (∀ i,0≤cap α i) ∧
    (∀ (i : ℕ) (t : ℝ),t∈Ioc (0:ℝ) 1 → shiftJacobian α i t≤cap α i) ∧
    (∑' i : ℕ, ENNReal.ofReal (cap α (i+1))) ≤ ENNReal.ofReal (1/100) := by
  have pos (i : ℕ) (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) :
      shiftJacobian α ((i:ℝ)+1) t ≤ cap α (i+1) := by
    apply le_csSup _ (mem_image_of_mem _ ht)
    refine ⟨(1/105)*(1/((i:ℝ)+1)-1/(((i:ℝ)+1)+1)),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact shift_weight_majorant ha (by have := Nat.cast_nonneg (α:=ℝ) i; linarith) hx.1 hx.2
  have nn (i : ℕ) : 0≤cap α i := by
    cases i with
    | zero => exact zero_le_one
    | succ i =>
      apply le_trans _ (pos i 1 ⟨zero_lt_one,le_rfl⟩)
      unfold shiftJacobian
      exact div_nonneg (mul_nonneg (div_nonneg (sqrt_nonneg _) zero_le_one) (physical_chiral_nonneg (by linarith) _))
        (physical_chiral_nonneg (by linarith) _)
  have sm := summed_shift_weights ha
  refine ⟨nn,?_,?_⟩
  · intro i t ht
    cases i with
    | zero => exact shift_jacobian_le_one (by linarith) (by norm_num) ht.1
    | succ i => simpa only [Nat.cast_succ] using pos i t ht
  · rw [←ENNReal.ofReal_tsum_of_nonneg (fun i => nn (i+1)) sm.1]
    exact ENNReal.ofReal_le_ofReal sm.2.le

private theorem disk_in_box {r : ℝ} (hr : 0≤r) (hr1 : r≤criticalSlit) :
    {p | inDisk r p} ∩ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) ⊆ Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1 := by
  have hT := critical_slit_value.1
  have H := Real.self_le_sinh_iff.2 (show 0≤π*criticalSlit/2 by positivity)
  rw [critical_slit_value.2] at H
  have p3 : 3≤π := by have h := Real.sin_le (show 0≤π/6 by positivity); rw [Real.sin_pi_div_six] at h; linarith
  have tr : r≤2/3 := by linarith only [mul_le_mul_of_nonneg_right p3 hT.le,H,hr1]
  intro p hp
  have hp' : p.1^2+p.2^2≤2*r^2 := hp.1
  have hh := pow_le_pow_left₀ hr tr 2
  exact ⟨⟨hp.2.1,by nlinarith [sq_nonneg p.2,sq_nonneg (p.1-1)]⟩,
    ⟨hp.2.2,by nlinarith [sq_nonneg p.1,sq_nonneg (p.2-1)]⟩⟩

/-- The integrated rectangle telescope. Its only analytic decay premise is the zero-at-infinity
property of the original Fourier eigenfunction. -/
theorem disk_telescope_mass {α r : ℝ} (ha : 100≤α) (hr : 0≤r) (hr1 : r≤criticalSlit)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hdec : Tendsto f (cocompact _) (𝓝 0)) :
    let μ := cardyPlane α (Ioi 0) (Ioi 0)
    let D := {p | inDisk r p}
    let U := fun p => ENNReal.ofReal |mixedDifference α f p|
    (∫⁻ p in D,ENNReal.ofReal |f p| ∂μ) ≤ (∫⁻ p in D,U p ∂μ)+ENNReal.ofReal (1/40)*(∫⁻ p,U p ∂μ) := by
  let μ := cardyPlane α (Ioi 0) (Ioi 0)
  let D := {p | inDisk r p}
  let U := fun p => ENNReal.ofReal |mixedDifference α f p|
  let V := fun (i j : ℕ) p => U (coordinateShift α i j p)
  let T := ∫⁻ p,U p ∂μ
  let I := ∫⁻ p in D,U p ∂μ
  let A := fun i j : ℕ => ∫⁻ p in D,V i j p ∂μ
  let C := fun i => ENNReal.ofReal (cap α i)
  let S := ∑' j : ℕ,C (j+1)
  have hα : 2≤α := by linarith
  have md : MeasurableSet D := (measurableSet_le (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const)
  have um : Measurable U := by
    apply ENNReal.measurable_ofReal.comp
    apply continuous_abs.measurable.comp
    unfold mixedDifference
    apply Measurable.add
    · exact (hf.sub (hf.comp (by unfold shiftedRadius; fun_prop))).sub (hf.comp (by unfold shiftedRadius; fun_prop))
    · exact hf.comp (by unfold coordinateShift shiftedRadius; fun_prop)
  have vm (i j : ℕ) : Measurable (V i j) := um.comp (by unfold coordinateShift shiftedRadius; fun_prop)
  obtain ⟨cn,cb,cs⟩ := cap_facts ha
  have supp : ∀ᵐ p ∂μ.restrict D,p∈Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) := by
    apply ae_restrict_of_ae
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have mass : (∫⁻ p in D,ENNReal.ofReal |f p| ∂μ) ≤ ∑' i : ℕ,∑' j : ℕ,A i j := by
    calc
      _ ≤ ∫⁻ p in D,∑' i : ℕ,∑' j : ℕ,V i j p ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [supp] with p hp
        exact absolute_telescope (by linarith) f hdec p hp.1.le hp.2.le
      _ = _ := by
        rw [lintegral_tsum (fun i => (Measurable.tsum (fun j => vm i j)).aemeasurable)]
        congr 1
        funext i
        exact lintegral_tsum (fun j => (vm i j).aemeasurable)
  have hle : μ.restrict D ≤ cardyPlane α (Ioc 0 1) (Ioc 0 1) := by
    dsimp only [μ,cardyPlane]
    rw [←restrict_withDensity (measurableSet_Ioi.prod measurableSet_Ioi),
      ←restrict_withDensity (measurableSet_Ioc.prod measurableSet_Ioc),Measure.restrict_restrict md]
    exact Measure.restrict_mono (disk_in_box hr hr1) le_rfl
  have pair (i j : ℕ) : A i j ≤ (C i*C j)*T := by
    refine (lintegral_mono' hle (le_refl (V i j))).trans ?_
    exact coordinate_shift_mass hα (Nat.cast_nonneg i) (Nat.cast_nonneg j) (cn i) (cn j)
      measurableSet_Ioc measurableSet_Ioc Ioc_subset_Ioi_self Ioc_subset_Ioi_self (cb i) (cb j) U um
  have z : A 0 0=I := by
    apply lintegral_congr_ae
    filter_upwards [supp] with p hp
    simp [V,U,coordinateShift,shiftedRadius,Real.sqrt_sq hp.1.le,Real.sqrt_sq hp.2.le]
  have c0 : C 0=1 := by simp [C,cap]
  have sum : (∑' j,C j)=1+S := by rw [tsum_eq_zero_add' CompleteLattice.summable,c0]
  have tail (i : ℕ) : (∑' j,A i j) ≤ (C i*(1+S))*T := by
    rw [←sum]
    simp_rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_right]
    exact tsum_le_tsum (pair i)
  have first : (∑' j,A 0 j) ≤ I+S*T := by
    rw [tsum_eq_zero_add' CompleteLattice.summable,z]
    apply add_le_add_right
    dsimp only [S]
    rw [←ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun j => by simpa [c0] using pair 0 (j+1)
  have allTail : (∑' i : ℕ,∑' j,A (i+1) j) ≤ (S*(1+S))*T := by
    apply (tsum_le_tsum (fun i => tail (i+1))).trans_eq
    simp only [ENNReal.tsum_mul_right,S]
  change _ ≤ I+ENNReal.ofReal (1/40)*T
  apply mass.trans
  rw [tsum_eq_zero_add' (f:=fun i => ∑' j,A i j) CompleteLattice.summable]
  apply (add_le_add first allTail).trans
  rw [add_assoc,←add_mul]
  apply add_le_add_right
  apply mul_le_mul_left
  have hs : S≤ENNReal.ofReal (1/100) := cs
  have K := add_le_add hs (mul_le_mul' hs (add_le_add_right hs 1))
  apply K.trans
  rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num) (by norm_num),
    ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end ModularTwelve
