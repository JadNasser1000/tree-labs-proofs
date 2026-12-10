module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth descent under squaring at the fixed point of a rotation.
An even smooth function of a signed radius is smooth in its squared radius,
including one-sided derivatives of every order at the pole. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.RadialSmooth
open Set Filter MeasureTheory Real
open scoped Topology ContDiff

def divided (f : ℝ → ℝ) (r : ℝ) := ∫ t in (0:ℝ)..1, deriv f (t*r)

theorem divided_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (divided f) := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have h : ContDiff ℝ ∞ (Function.uncurry (fun r t : ℝ => deriv f (t*r))) :=
    hd.comp (contDiff_snd.mul contDiff_fst)
  unfold divided
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using
    h.parametric_integral (μ:=volume) (k:=Icc (0:ℝ) 1) (s₀:=Ioc (0:ℝ) 1)
      isCompact_Icc Ioc_subset_Icc_self (by simp)

theorem mul_divided {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    r * divided f r = f r - f 0 := by
  by_cases hr : r=0
  · simp [hr]
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  rw [divided,intervalIntegral.integral_comp_mul_right _ hr,zero_mul,one_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ =>
      (hf.differentiable (by simp) x).hasDerivAt) (hd.continuous.intervalIntegrable _ _)]
  simp [smul_eq_mul,hr]

theorem odd_quotient {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (odd : ∀ r, f (-r) = -f r) :
    (∀ r, f r = r*divided f r) ∧ (∀ r, divided f (-r) = divided f r) := by
  have z : f 0 = 0 := by have h := odd 0; simp only [neg_zero] at h; linarith
  have eq (r : ℝ) : f r = r*divided f r := by rw [mul_divided hf,z,sub_zero]
  refine ⟨eq,fun r => ?_⟩
  by_cases hr : r=0
  · simp [hr]
  · apply mul_left_cancel₀ hr
    linarith only [eq (-r),eq r,odd r]

theorem odd_derivative_of_even {f : ℝ → ℝ} (ev : ∀ r, f (-r) = f r) (r : ℝ) :
    deriv f (-r) = -deriv f r := by
  have h := deriv_comp_neg f r
  rw [show (fun x => f (-x)) = f from funext ev] at h
  linarith

def next (f : ℝ → ℝ) (r : ℝ) := divided (deriv f) r / 2
def inSquare (f : ℝ → ℝ) (u : ℝ) := f (sqrt u)

theorem square_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ev : ∀ r, f (-r)=f r)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivWithinAt (inSquare f) (inSquare (next f) u) (Ici 0) u := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have hq := (odd_quotient hd (odd_derivative_of_even ev)).1
  have hn : Continuous (inSquare (next f)) :=
    (((divided_smooth hd).continuous.div_const 2).comp continuous_sqrt)
  have inside (v : ℝ) (hv : 0 < v) : HasDerivAt (inSquare f) (inSquare (next f) v) v := by
    have h := ((hf.differentiable (by simp) _).hasDerivAt).comp v (Real.hasDerivAt_sqrt hv.ne')
    convert h using 1
    · rfl
    · unfold inSquare next
      rw [hq]; field_simp [Real.sqrt_ne_zero'.mpr hv]
  rcases hu.eq_or_lt with h|h
  · subst u
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioi 0)
      (fun v hv => (inside v hv).differentiableAt.differentiableWithinAt)
      ((hf.continuous.comp continuous_sqrt).continuousAt.continuousWithinAt) self_mem_nhdsWithin
    apply Tendsto.congr' (f₁:=inSquare (next f))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with x hx using (inside x hx).deriv.symm
    · exact hn.continuousAt.continuousWithinAt
  · exact (inside u h).hasDerivWithinAt

theorem even_in_square {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ev : ∀ r, f (-r)=f r) :
    ContDiffOn ℝ ∞ (inSquare f) (Ici 0) ∧ ∀ r : ℝ, inSquare f (r^2) = f r := by
  have recurs (k : Nat) : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → (∀ r, g (-r) = g r) →
      ContDiffOn ℝ k (inSquare g) (Ici 0) := by
    induction k with
    | zero => intro g hg _; exact contDiffOn_zero.mpr (hg.continuous.comp continuous_sqrt).continuousOn
    | succ k ih =>
      intro g hg he
      have hd := (contDiff_infty_iff_deriv.mp hg).2
      have hk : ContDiff ℝ ∞ (next g) := (divided_smooth hd).div_const 2
      have en (r : ℝ) : next g (-r) = next g r :=
        congrArg (· / 2) ((odd_quotient hd (odd_derivative_of_even he)).2 r)
      rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
      refine ⟨fun u hu => (square_derivative hg he hu).differentiableWithinAt,by simp,?_⟩
      exact (ih _ hk en).congr (fun u hu => (square_derivative hg he hu).derivWithin
        (uniqueDiffOn_Ici 0 u hu))
  refine ⟨contDiffOn_infty.mpr (fun k => recurs k f hf ev),fun r => ?_⟩
  simp only [inSquare,Real.sqrt_sq_eq_abs]
  rcases le_total 0 r with h|h
  · simp [abs_of_nonneg h]
  · simpa [abs_of_nonpos h] using ev r

end KerrNewmanAdSMOTS.RadialSmooth
