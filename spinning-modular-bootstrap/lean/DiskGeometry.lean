import Diagonal
import Tangent

namespace ModularTwelve
open MeasureTheory Set Real
open scoped ENNReal

def inDisk (r : ℝ) (p : ℝ × ℝ) : Prop := p.1^2+p.2^2≤2*r^2
noncomputable def quadrantDiskMass (r : ℝ) (f : ℝ × ℝ → ℝ≥0∞) :=
  ∫⁻ p,quadrantPart (({p | inDisk r p}).indicator f) p
noncomputable def quadrantOutsideMass (r : ℝ) (f : ℝ × ℝ → ℝ≥0∞) :=
  ∫⁻ p,quadrantPart (({p | ¬inDisk r p}).indicator f) p

private theorem disk_meas (r : ℝ) : MeasurableSet {p | inDisk r p} :=
  measurableSet_le (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const

private theorem disk_swap (r : ℝ) (p : ℝ × ℝ) : inDisk r p.swap ↔ inDisk r p := by
  dsimp [inDisk]; rw [add_comm]

private theorem inside_order (r x δ : ℝ) (hr : 0≤r) :
    (0≤x-δ ∧ x-δ≤x+δ) ∧ inDisk r (x+δ,x-δ) ↔
    δ∈Icc 0 (r/√2) ∧ x∈Icc δ (√(r^2-δ^2)) := by
  have ht : (0:ℝ)<√2 := by positivity
  have ht2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  constructor
  · rintro ⟨⟨h1,h2⟩,hin⟩
    change (x+δ)^2+(x-δ)^2≤2*r^2 at hin
    have hδ : 0≤δ := by linarith
    have hx : δ≤x := by linarith
    have hd : δ*√2≤r := by
      apply le_of_sq_le_sq _ hr
      rw [mul_pow,ht2]
      nlinarith only [hin,pow_le_pow_left₀ hδ hx 2]
    exact ⟨⟨hδ,(le_div_iff₀ ht).2 hd⟩,hx,Real.le_sqrt_of_sq_le (by nlinarith only [hin])⟩
  · rintro ⟨⟨hδ,hdr⟩,⟨hx,hx1⟩⟩
    have hp := (le_div_iff₀ ht).1 hdr
    have h := pow_le_pow_left₀ (mul_nonneg hδ ht.le) hp 2
    rw [mul_pow,ht2] at h
    have hn : 0≤r^2-δ^2 := by nlinarith only [h,sq_nonneg δ]
    have hi := pow_le_pow_left₀ (hδ.trans hx) hx1 2
    rw [Real.sq_sqrt hn] at hi
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    change (x+δ)^2+(x-δ)^2 ≤ 2*r^2
    linarith only [hi]

private theorem ordered_meas {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p => orderedPart f (diagonalMap p)) := by
  have ho : Measurable (orderedPart f) := Measurable.ite
    ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
    hf measurable_const
  exact ho.comp (by unfold diagonalMap; fun_prop)

/-- Exact quadrant-to-offset formula on the physical disk, including the factor four. -/
theorem disk_slice_mass {r : ℝ} (hr : 0≤r) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : Measurable f) (hs : ∀ p,f p.swap=f p) :
    quadrantDiskMass r f = 4*(∫⁻ δ in Icc 0 (r/√2),∫⁻ x in Icc δ (√(r^2-δ^2)), f (x+δ,x-δ)) := by
  let F := ({p | inDisk r p}).indicator f
  have hF : Measurable F := hf.indicator (disk_meas r)
  have fs (p : ℝ × ℝ) : F p.swap=F p := by
    by_cases hp : inDisk r p <;> simp [F,hp,disk_swap,hs]
  change (∫⁻ p,quadrantPart F p)=_
  rw [quadrant_to_slices F hF fs]
  congr 1
  rw [show (volume : Measure (ℝ × ℝ))=volume.prod volume from rfl,lintegral_prod_symm _ (ordered_meas hF).aemeasurable,
    ←lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro δ
  by_cases hd : δ∈Icc 0 (r/√2)
  · rw [Set.indicator_of_mem hd,←lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro x
    have eq := inside_order r x δ hr
    by_cases ho : 0≤x-δ ∧ x-δ≤x+δ
    · by_cases hi : inDisk r (x+δ,x-δ)
      · have hx := (eq.1 ⟨ho,hi⟩).2
        simp [orderedPart,diagonalMap,F,ho,hi,hx]
      · have hx : x∉Icc δ (√(r^2-δ^2)) := fun h => hi (eq.2 ⟨hd,h⟩).2
        simp [orderedPart,diagonalMap,F,ho,hi,hx]
    · have hx : x∉Icc δ (√(r^2-δ^2)) := fun h => ho (eq.2 ⟨hd,h⟩).1
      simp only [orderedPart,diagonalMap,ho,↓reduceIte,Set.indicator_of_notMem hx]
  · rw [Set.indicator_of_notMem hd]
    have E (x : ℝ) : orderedPart F (diagonalMap (x,δ))=0 := by
      by_cases ho : 0≤x-δ ∧ x-δ≤x+δ
      · have hi : ¬inDisk r (x+δ,x-δ) := fun h => hd ((inside_order r x δ hr).1 ⟨ho,h⟩).1
        simp [orderedPart,diagonalMap,F,ho,hi]
      · simp only [orderedPart,diagonalMap,ho,↓reduceIte]
    simp [E]

/-- Positive tails on all admissible diagonal offsets occupy a subset of the ordered exterior. -/
theorem disk_slice_exterior {r : ℝ} (hr : 0≤r) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : Measurable f) (hs : ∀ p,f p.swap=f p) :
    4*(∫⁻ δ in Icc 0 (r/√2),∫⁻ x in Ioi (√(r^2-δ^2)),f (x+δ,x-δ)) ≤ quadrantOutsideMass r f := by
  let F := ({p | ¬inDisk r p}).indicator f
  have hF : Measurable F := hf.indicator (disk_meas r).compl
  have fs (p : ℝ × ℝ) : F p.swap=F p := by
    by_cases hp : inDisk r p <;> simp [F,hp,disk_swap,hs]
  change _ ≤ ∫⁻ p,quadrantPart F p
  rw [quadrant_to_slices F hF fs]
  apply mul_le_mul_right
  rw [show (volume : Measure (ℝ × ℝ))=volume.prod volume from rfl,lintegral_prod_symm _ (ordered_meas hF).aemeasurable]
  refine le_trans ?_ (setLIntegral_le_lintegral (Icc 0 (r/√2)) _)
  apply lintegral_mono_ae
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro δ hd
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioi (√(r^2-δ^2))) _)
  apply lintegral_mono_ae
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro x hx
  have hδ := hd.1
  have ht := (le_div_iff₀ (show (0:ℝ)<√2 by positivity)).1 hd.2
  have sq := pow_le_pow_left₀ (mul_nonneg hδ (Real.sqrt_nonneg _)) ht 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at sq
  have hsx : δ ≤ √(r^2-δ^2) := Real.le_sqrt_of_sq_le (by linarith only [sq])
  have ho : 0≤x-δ ∧ x-δ≤x+δ := by constructor <;> linarith [show √(r^2-δ^2)<x from hx]
  have hi : ¬inDisk r (x+δ,x-δ) := fun h => (not_le_of_gt hx) ((inside_order r x δ hr).1 ⟨ho,h⟩).2.2
  simp [orderedPart,diagonalMap,F,ho,hi]

end ModularTwelve
