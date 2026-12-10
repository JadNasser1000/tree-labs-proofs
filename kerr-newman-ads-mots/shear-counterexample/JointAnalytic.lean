import Nagumo
import LocalTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace Treelabs.JointAnalytic
open Metric Filter
open scoped Topology NNReal ENNReal
set_option maxHeartbeats 2500000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
private def Bounded (R : ℝ) (k : Nat) (A : ℝ) (f : E → F) :=
  ∀ z, ‖z‖ < R → ‖f z‖*(R-‖z‖)^k ≤ A
private theorem directional (R A : ℝ) (p : Nat) (v : E) (hv : ‖v‖ = 1) (f : E → F)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (ha : 0 ≤ A) (h : Bounded R p A f) :
    Bounded R (p+1) (2*Real.exp 1*((p:ℝ)+1)*A) (fun z => fderiv ℂ f z v) := by
  intro z hz
  let d := (R-‖z‖)
  have hd : 0 < d := sub_pos.mpr hz
  let r := d / ((p:ℝ)+2)
  have hr : 0 < r := div_pos hd (by positivity)
  have hrlt : r < d := by
    apply (div_lt_iff₀ (by positivity : 0 < (p:ℝ)+2)).2
    nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) p)]
  let L : ℂ → E := fun w => z + w • v
  have hL (w : ℂ) : ‖L w‖ ≤ ‖z‖ + ‖w‖ := by
    simpa only [L,norm_smul,hv,mul_one] using norm_add_le z (w • v)
  have hmaps (w : ℂ) (hw : ‖w‖ ≤ r) : ‖L w‖ < R := by
    have hb := hL w
    dsimp [d] at hrlt
    linarith
  have hline (w : ℂ) : HasDerivAt L v w := by
    simpa [L] using ((hasDerivAt_id w).smul_const v).const_add z
  have oncl : DifferentiableOn ℂ (f ∘ L) (closedBall 0 r) := by
    intro w hw
    have hh := hmaps w (by simpa using hw)
    exact (((hf.differentiableAt (isOpen_ball.mem_nhds (by simpa using hh)))).comp w
      (hline w).differentiableAt).differentiableWithinAt
  have cauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) hr
    (oncl.diffContOnCl_ball (by rfl)) (C := A/(d-r)^p) (by
      intro w hw
      have hn : ‖w‖ = r := by simpa using hw
      have hw' := hmaps w hn.le
      have hdel : d-r ≤ (R-‖L w‖) := by
        have hh := hL w
        dsimp [d]; linarith
      apply (le_div_iff₀ (pow_pos (sub_pos.mpr hrlt) _)).2
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hrlt.le) hdel _) (norm_nonneg _)).trans (h _ hw'))
  have hdz : deriv (f ∘ L) 0 = fderiv ℂ f z v := by
    have hdiff := hf.differentiableAt (isOpen_ball.mem_nhds (by simpa using hz))
    exact (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) (by simp [L])).deriv
  rw [hdz] at cauchy
  have hratio : d/(d-r) = 1+((p:ℝ)+1)⁻¹ := by
    apply (div_eq_iff (sub_pos.mpr hrlt).ne').2
    dsimp [r]
    field_simp; ring
  have hpow : (d/(d-r))^p ≤ Real.exp 1 := by
    rw [hratio]
    apply le_trans _ (Real.one_add_inv_pow_le_exp (n := p+1))
    push_cast
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by
      have hn : 0 ≤ ((p:ℝ)+1)⁻¹ := by positivity
      linarith)
  have halg : A/(d-r)^p/r*d^(p+1) = A*((p:ℝ)+2)*(d/(d-r))^p := by
    rw [div_pow,pow_succ]
    dsimp only [r]; field_simp
  change ‖fderiv ℂ f z v‖*d^(p+1) ≤ _
  calc
    _ ≤ A/(d-r)^p/r*d^(p+1) := mul_le_mul_of_nonneg_right cauchy (by positivity)
    _ = _ := halg
    _ ≤ A*((p:ℝ)+2)*Real.exp 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg ha (Real.exp_pos 1).le) (Nat.cast_nonneg (α := ℝ) p)]

private theorem iter_bound (R C : ℝ) (hC : 0 ≤ C) (f : E → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hb : ∀ z, ‖z‖ < R → ‖f z‖ ≤ C) (k : Nat) :
    Bounded R k ((2*Real.exp 1)^k*(k.factorial:ℝ)*C) (iteratedFDeriv ℂ k f) := by
  induction k with
  | zero =>
    intro z hz
    simpa [norm_iteratedFDeriv_zero] using hb z hz
  | succ k ih =>
    let g := iteratedFDeriv ℂ k f
    have dg : DifferentiableOn ℂ g (ball 0 R) := by
      intro z hz
      exact (((hf z hz).contDiffAt (n := (k+1:ℕ))).differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_self k))).differentiableWithinAt
    have hA : 0 ≤ (2*Real.exp 1)^k*(k.factorial:ℝ)*C := by positivity
    intro z hz
    have hδ : 0 < (R-‖z‖)^(k+1) := pow_pos (sub_pos.mpr hz) _
    have he : ‖fderiv ℂ g z‖ ≤
        (2*Real.exp 1*((k:ℝ)+1)*((2*Real.exp 1)^k*(k.factorial:ℝ)*C))/(R-‖z‖)^(k+1) := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro w hw
      exact (le_div_iff₀ hδ).2 (directional R _ k w hw g dg hA ih z hz)
    have h := (le_div_iff₀ hδ).1 he
    rw [← norm_fderiv_iteratedFDeriv]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    convert h using 1 <;> ring

private def coeff (f : E → ℂ) (k : Nat) : E [×k]→L[ℂ] ℂ :=
  (k.factorial:ℂ)⁻¹ • iteratedFDeriv ℂ k f 0

private theorem coeff_bound (f : E → ℂ) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hb : ∀ z, ‖z‖ < R → ‖f z‖ ≤ C) (k : Nat) :
    ‖coeff f k‖ ≤ C*((2*Real.exp 1)/R)^k := by
  have hh := iter_bound R C hC f hf hb k 0 (by simpa using hR)
  simp only [norm_zero,sub_zero] at hh
  have hfac : (0:ℝ) < k.factorial := by positivity
  simp only [coeff,norm_smul,norm_inv,Complex.norm_natCast,div_pow]
  field_simp [hR.ne',hfac.ne']
  nlinarith only [hh]

private theorem on_line (f : E → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (z : E) (hz : 2*‖z‖ < R) :
    HasSum (fun k => coeff f k (fun _ => z)) (f z) := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have hL : L (0:ℂ) = 0 := by simp [L]
  obtain ⟨p,r,hp⟩ := hf 0 (mem_ball_self hR)
  have he : HasFPowerSeriesAt f p (L 0) := by rw [hL]; exact hp.hasFPowerSeriesAt
  obtain ⟨r',hq⟩ := he.compContinuousLinearMap (u := L)
  have deriv_line (k : Nat) : iteratedDeriv k (f ∘ L) 0 = iteratedFDeriv ℂ k f 0 (fun _ => z) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,← hq.factorial_smul,← hp.factorial_smul]
    simp [FormalMultilinearSeries.compContinuousLinearMap,L]
  have ha : DifferentiableOn ℂ (f ∘ L) (ball (0:ℂ) 2) := by
    intro s hs
    have hn : ‖s‖ < 2 := by simpa using hs
    have hzr : ‖L s‖ < R := by
      simp [L,norm_smul]; nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (norm_nonneg z)]
    exact ((hf _ (by simpa using hzr)).differentiableAt.comp s L.differentiableAt).differentiableWithinAt
  have ht := Complex.hasSum_taylorSeries_on_ball ha (z := 1) (by simp)
  simpa [coeff,deriv_line,L,Function.comp_apply] using ht
/-- Local Weierstrass theorem on a complex normed vector space. A summable
uniform bound for the analytic summands gives a convergent multilinear
Taylor series of their sum on a common ball. -/
theorem analytic_sum {R : ℝ} (hR : 0 < R) (f : Nat → E → ℂ) (M : Nat → ℝ)
    (hM : ∀ n, 0 ≤ M n) (hs : Summable M)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (ball 0 R))
    (hb : ∀ n z, ‖z‖ < R → ‖f n z‖ ≤ M n) :
    AnalyticAt ℂ (fun z => ∑' n, f n z) 0 := by
  let L := 2*Real.exp 1/R
  have hL : 0 < L := by dsimp [L]; positivity
  have hC (n k) : ‖coeff (f n) k‖ ≤ M n*L^k := coeff_bound _ hR (hM n) (hf n) (hb n) k
  have hcoeff (k : Nat) : Summable fun n => coeff (f n) k :=
    Summable.of_norm_bounded (hs.mul_right (L^k)) (fun n => hC n k)
  let P : FormalMultilinearSeries ℂ E ℂ := fun k => ∑' n, coeff (f n) k
  let r : ℝ≥0 := ⟨min (R/2) (1/(2*L)),lt_min (by positivity) (by positivity) |>.le⟩
  have hr : 0 < (r:ℝ) := lt_min (by positivity) (by positivity)
  have hLr : L*(r:ℝ) ≤ 1 := by
    have h₀ : (r:ℝ) ≤ 1/(2*L) := min_le_right ..
    have hh := (le_div_iff₀ (by positivity : 0 < 2*L)).mp h₀
    linarith
  refine ⟨P,r,⟨P.le_radius_of_bound (∑' n, M n) (fun k => ?_),
    ENNReal.coe_pos.mpr (show 0 < r from hr),?_⟩⟩
  · have hnorm := tsum_of_norm_bounded (hs.mul_right (L^k)).hasSum (fun n => hC n k)
    change ‖∑' n, coeff (f n) k‖*(r:ℝ)^k ≤ _
    calc
      _ ≤ (∑' n, M n*L^k)*(r:ℝ)^k := by gcongr
      _ = (∑' n, M n)*(L*(r:ℝ))^k := by rw [tsum_mul_right,mul_pow,mul_assoc]
      _ ≤ _ := mul_le_of_le_one_right (tsum_nonneg hM) (pow_le_one₀ (by positivity) hLr)
  · intro z hz
    rw [Metric.eball_coe] at hz
    have hzr : ‖z‖ < (r:ℝ) := by simpa using hz
    have hzR : 2*‖z‖ < R := by
      have := hzr.trans_le (show (r:ℝ) ≤ R/2 from min_le_left ..); linarith
    let q := L*‖z‖
    have hq : 0 ≤ q := mul_nonneg hL.le (norm_nonneg z)
    have hq' : q < 1 := (mul_lt_mul_of_pos_left hzr hL).trans_le hLr
    have hg : Summable fun k : Nat => q^k :=
      summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq')
    let T (n k : Nat) := coeff (f n) k (fun _ => z)
    have hbT (n k : Nat) : ‖T n k‖ ≤ M n*q^k := by
      calc
        _ ≤ ‖coeff (f n) k‖*‖z‖^k := by simpa using (coeff (f n) k).le_opNorm (fun _ => z)
        _ ≤ M n*L^k*‖z‖^k := mul_le_mul_of_nonneg_right (hC n k) (by positivity)
        _ = _ := by simp [q,mul_pow,mul_assoc]
    have hab : Summable (fun p : Nat × Nat => M p.1*q^p.2) :=
      summable_mul_of_summable_norm (by simpa [Real.norm_eq_abs,abs_of_nonneg (hM _)] using hs)
        (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hg)
    have hT : Summable (Function.uncurry T) := Summable.of_norm_bounded hab (fun p => hbT p.1 p.2)
    have hP (k : Nat) : P k (fun _ => z) = ∑' n, T n k :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ (fun _ => z)).map_tsum (hcoeff k)
    have hF (n : Nat) : ∑' k, T n k = f n z := (on_line _ hR (hf n) z hzR).tsum_eq
    simp only [hP,zero_add]
    rw [show (fun n => f n z) = (fun n => ∑' k, T n k) from funext (fun n => (hF n).symm)]
    rw [← hT.tsum_comm]
    exact hT.prod_symm.prod.hasSum

end Treelabs.JointAnalytic
