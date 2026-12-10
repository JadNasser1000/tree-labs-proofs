import WitnessSeed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace ModularTwelve
open Real Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable def pairMassStep (a D : ℝ) (f : ℕ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ,(Ico (((n:ℝ)-a)/D) (((n:ℝ)+1-a)/D)).indicator (fun _ => ENNReal.ofReal (f n)) t

theorem pair_mass_step_measurable (a D : ℝ) (f : ℕ → ℝ) : Measurable (pairMassStep a D f) :=
  Measurable.tsum (fun _ => measurable_const.indicator measurableSet_Ico)

theorem pair_mass_step_value {a D t : ℝ} (dp : 0<D) (h : 0≤a+D*t) (f : ℕ → ℝ) :
    pairMassStep a D f t=ENNReal.ofReal (f ⌊a+D*t⌋₊) := by
  have mem (n : ℕ) : t∈Ico (((n:ℝ)-a)/D) (((n:ℝ)+1-a)/D) ↔ ⌊a+D*t⌋₊=n := by
    rw [Nat.floor_eq_iff h,mem_Ico,div_le_iff₀ dp,lt_div_iff₀ dp]
    constructor <;> intro hh <;> constructor <;> linarith only [hh.1,hh.2]
  unfold pairMassStep
  rw [tsum_eq_single ⌊a+D*t⌋₊ (fun n hn => indicator_of_notMem (fun m => hn ((mem n).mp m).symm) _),
      indicator_of_mem ((mem _).mpr rfl)]

theorem pair_mass_step_integral {D : ℝ} (a : ℝ) {f : ℕ → ℝ} (nn : ∀n,0≤f n) (sm : Summable f) :
    (∫⁻ t : ℝ,pairMassStep a D f t)=ENNReal.ofReal ((∑' n,f n)/D) := by
  unfold pairMassStep
  rw [lintegral_tsum (fun _ => (measurable_const.indicator measurableSet_Ico).aemeasurable)]
  simp_rw [lintegral_indicator measurableSet_Ico,setLIntegral_const,Real.volume_Ico]
  have length (n : ℕ) : (((n:ℝ)+1-a)/D)-(((n:ℝ)-a)/D)=1/D := by ring
  simp_rw [length]
  rw [ENNReal.tsum_mul_right,←ENNReal.ofReal_tsum_of_nonneg nn sm,←ENNReal.ofReal_mul (tsum_nonneg nn)]
  congr 1; ring

theorem detuned_log_sum {d : ℝ} (hd : 39≤d) (x : ℝ) :
    Summable (fun n => -log (detunedPair d x n)) ∧
    (∑' n,-log (detunedPair d x n))= -log (∏' n,detunedPair d x n) := by
  have dp : 0<d := by linarith
  have B := detuned_pair_bounds hd x
  have major := ((summable_nat_add_iff 1).2 (site_decay dp)).mul_left (16*cosh (π*x))
  have sr : Summable (fun n => detunedPair d x n-1) :=
    major.of_norm_bounded (fun n => by rw [Real.norm_eq_abs]; exact (B n).2.2)
  have logs := Real.summable_log_one_add_of_summable sr
  have sl : Summable (fun n => log (detunedPair d x n)) := by
    simpa only [add_comm (1:ℝ),sub_add_cancel] using logs
  have P := Real.rexp_tsum_eq_tprod (fun i => (B i).1) sl
  rw [←P,Real.log_exp,tsum_neg]
  exact ⟨sl.neg,rfl⟩

end ModularTwelve

