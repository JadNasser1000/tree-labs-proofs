module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section

namespace Spriet.Converse

/-- The universal Rayleigh-quotient bound for the CHSH operator in the
all-prime witness. Observables can act on the full tensor product space. -/
theorem chsh_rayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A₀ A₁ B₀ B₁ : E →L[ℂ] E) (h₀ : A₀.adjoint = A₀) (h₁ : A₁.adjoint = A₁)
    (ha₀ : ‖A₀‖ ≤ 1) (ha₁ : ‖A₁‖ ≤ 1) (hb₀ : ‖B₀‖ ≤ 1) (hb₁ : ‖B₁‖ ≤ 1)
    (x : E) (hx : ‖x‖ = 1) :
    (inner ℂ x (A₀ (B₀ x - B₁ x) + A₁ (B₀ x + B₁ x))).re ≤ 2 * Real.sqrt 2 := by
  have bound (M : E →L[ℂ] E) (h : ‖M‖ ≤ 1) : ‖M x‖ ≤ 1 := by
    have h' := M.le_opNorm x
    simpa [hx] using h'.trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  have b₀ := sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr (bound B₀ hb₀)
  have b₁ := sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr (bound B₁ hb₁)
  have para := parallelogram_law_with_norm ℂ (B₀ x) (B₁ x)
  have sumsq : (‖B₀ x - B₁ x‖ + ‖B₀ x + B₁ x‖)^2 ≤ 8 := by
    nlinarith only [b₀,b₁,para,sq_nonneg (‖B₀ x - B₁ x‖ - ‖B₀ x + B₁ x‖)]
  have upper : ‖B₀ x - B₁ x‖ + ‖B₀ x + B₁ x‖ ≤ 2 * Real.sqrt 2 := by
    apply (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).mp
    nlinarith only [sumsq,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have half (A : E →L[ℂ] E) (hs : A.adjoint = A) (h : ‖A‖ ≤ 1) (v : E) :
      (inner ℂ x (A v)).re ≤ ‖v‖ := by
    rw [← A.adjoint_inner_left,hs]
    exact (re_inner_le_norm (𝕜 := ℂ) (A x) v).trans (by simpa using mul_le_mul_of_nonneg_right (bound A h) (norm_nonneg v))
  rw [inner_add_right,Complex.add_re]
  exact (add_le_add (half A₀ h₀ ha₀ _) (half A₁ h₁ ha₁ _)).trans upper

end Spriet.Converse
