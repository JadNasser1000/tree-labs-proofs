import R3.Small
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
noncomputable section
open Finset ComplexConjugate
namespace R3.Magic
variable {p : ℕ} [Fact p.Prime]
def normalize (f : Point p → ℂ) (x : Point p) := f x / (Real.sqrt (energy f) : ℂ)

lemma norm_energy (f : Point p → ℂ) (hf : 0 < energy f) : energy (normalize f) = 1 := by
  change ∑ x, ‖f x / (Real.sqrt (energy f) : ℂ)‖^2 = _
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hf.le, ← sum_div]
  exact div_self hf.ne'

lemma norm_purity (f : Point p → ℂ) (hf : 0 < energy f) :
    purity (normalize f) = purity f / (energy f)^4 := by
  have h (a b : Point p) : amp (normalize f) a b = amp f a b / (energy f : ℂ) := by
    unfold amp normalize
    rw [sum_div]
    apply sum_congr rfl
    intro x _
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt hf.le]
    ring
  simp only [purity, spectrum, h, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hf, ← sum_div]
  ring

lemma continuous_energy : Continuous (energy (p := p)) := by
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).norm.pow 2)
lemma continuous_purity : Continuous (purity (p := p)) := by
  unfold purity spectrum amp
  fun_prop


abbrev State := Point 3 → ℂ
abbrev Label := Point 3 × Point 3
def QutritClaim : Prop := ∀ f : State, energy f = 1 → 17/81 ≤ purity f
theorem attain3 : ∃ f : State, energy f = 1 ∧ purity f = 17/81 := by
  obtain ⟨f,h,e⟩ := smallAttain ok3
  exact ⟨f,h,by rw [e]; norm_num [target]⟩

def minimum (f : State) := energy f = 1 ∧ ∀ g : State, energy g = 1 → purity f ≤ purity g

theorem minimum_exists : ∃ f, minimum f := by
  let S : Set State := {f | energy f = 1}
  have hc : IsClosed S := isClosed_eq continuous_energy continuous_const
  have hs : S ⊆ Metric.closedBall 0 1 := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    intro x
    have he : energy z = 1 := hz
    have hu : ‖z x‖^2 ≤ energy z :=
      single_le_sum (f := fun y => ‖z y‖^2) (fun y _ => sq_nonneg _) (mem_univ x)
    nlinarith
  have hk := (isCompact_closedBall (0 : State) 1).of_isClosed_subset hc hs
  obtain ⟨z,hz,_⟩ := attain3
  obtain ⟨f,hf,hm⟩ := hk.exists_isMinOn (show S.Nonempty from ⟨z,hz⟩) continuous_purity.continuousOn
  exact ⟨f,hf,fun _ hg => hm hg⟩

theorem homogeneous_min {f : State} (hm : minimum f) (g : State) :
    purity f * energy g ^ 4 ≤ purity g := by
  have hn : 0 ≤ energy g := sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 4 ≠ 0), mul_zero]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have he := hm.2 _ (norm_energy g h)
  rw [norm_purity g h] at he
  exact (le_div_iff₀ (pow_pos h 4)).mp he

def line (z h : State) (t : ℝ) : State := fun x => z x + (t:ℂ)*h x
def dAmp (z h : State) (w : Label) :=
  ∑ x, (conj (h x) * z (x+w.1) + conj (z x) * h (x+w.1)) * phase x w.2
def J (z h : State) : ℝ :=
  (∑ w : Label, 4 * spectrum z w * inner ℝ (amp z w.1 w.2) (dAmp z h w)) / 9
def R (z h : State) : ℝ := 8 * ∑ x, inner ℝ (z x) (h x)

lemma line_zero (z h : State) : line z h 0 = z := by ext; simp [line]
lemma dline (z h : State) (x : Point 3) :
    HasDerivAt (fun t => line z h t x) (h x) 0 := by
  simpa [line] using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (h x)).const_add (z x))
lemma dline_conj (z h : State) (x : Point 3) :
    HasDerivAt (fun t => conj (line z h t x)) (conj (h x)) 0 := by
  simpa [line] using dline (conj ∘ z) (conj ∘ h) x

lemma amp_deriv (z h : State) (w : Label) :
    HasDerivAt (fun t => amp (line z h t) w.1 w.2) (dAmp z h w) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [line_zero] using (((dline_conj z h i).mul (dline z h (i+w.1))).mul_const (phase i w.2))

lemma purity_deriv (z h : State) :
    HasDerivAt (fun t => purity (line z h t)) (J z h) 0 := by
  unfold purity J
  simp only [Nat.cast_ofNat, show (3:ℝ)^2 = 9 by norm_num]
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro w _
  have h1 := (amp_deriv z h w).norm_sq
  convert (h1.mul h1) using 1
  · ext t; simp [spectrum,sq]
  · simp only [spectrum,line_zero]; ring
lemma norm4_deriv (z h : State) (hz : energy z = 1) :
    HasDerivAt (fun t => energy (line z h t)^4) (R z h) 0 := by
  have h1 : HasDerivAt (fun t => energy (line z h t)) (∑ i, 2*inner ℝ (z i) (h i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [line_zero] using (dline z h i).norm_sq
  convert h1.pow 4 using 1
  simp only [line_zero, hz,one_pow,← mul_sum,R]
  norm_num
  ring

def stationary (z : State) := ∀ h : State, J z h = purity z * R z h
theorem at_min {z : State} (hz : minimum z) : stationary z := by
  intro h
  let F (t : ℝ) := purity (line z h t) - purity z * energy (line z h t)^4
  have hm : IsLocalMin F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    unfold F
    rw [line_zero,hz.1,one_pow,mul_one,sub_self]
    exact sub_nonneg.mpr (homogeneous_min hz _)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    ((purity_deriv z h).sub ((norm4_deriv z h hz.1).const_mul (purity z))))

theorem restricted_iff : QutritClaim ↔ ∀ z : State, energy z = 1 → stationary z → 17/81 ≤ purity z := by
  constructor
  · exact fun h z hz _ => h z hz
  · intro h z hz
    obtain ⟨w,hw⟩ := minimum_exists
    exact (h w hw.1 (at_min hw)).trans (hw.2 z hz)
end R3.Magic
namespace R3.Magic
#print axioms attain3
#print axioms minimum_exists
#print axioms homogeneous_min
#print axioms purity_deriv
#print axioms at_min
#print axioms restricted_iff
end R3.Magic
