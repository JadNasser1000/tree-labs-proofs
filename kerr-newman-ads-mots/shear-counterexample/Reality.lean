import AnalyticCollar
import LocalStar

noncomputable section
namespace Treelabs.Cauchy
open Treelabs.Nagumo Treelabs.CollarProgram
set_option maxHeartbeats 1500000
abbrev Reflects {E : Type} [Star E] (f : E → ℂ) := ∀ x, f (star x) = star (f x)

theorem reflects_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] [ContinuousStar E] (f : E → ℂ)
    (v : E) (hv : star v = v) (h : Reflects f) :
    Reflects (fun x => fderiv ℂ f x v) := by
  have e : star ∘ f ∘ star = f := by funext x; simp [Function.comp_def,h x]
  intro x
  by_cases hd : DifferentiableAt ℂ f x
  · have he := hd.hasFDerivAt.star_star
    rw [e] at he
    exact (congrArg (fun (L : E →L[ℂ] ℂ) => L v) he.fderiv).trans (by simp [hv])
  · have hd' : ¬DifferentiableAt ℂ f (star x) := by
      intro h'
      have he := h'.star_star
      rw [e,star_star] at he
      exact hd he
    simp [fderiv_zero_of_not_differentiableAt hd,fderiv_zero_of_not_differentiableAt hd']

theorem axis_real (i : Fin 2) : star (axis i) = axis i := by
  ext j
  by_cases h : j=i
  · subst j; simp [axis]
  · simp [axis,Pi.single_eq_of_ne h]

theorem reflects_angular (i : Fin 2) {f : Field} (h : Reflects f) : Reflects (D i f) :=
  reflects_derivative f _ (axis_real i) h

theorem reflects_normal (n : Nat) {F : Profile} (h : Reflects F) : Reflects (normalD n F) := by
  induction n with
  | zero => exact h
  | succ n ih => exact reflects_derivative _ _ (Prod.ext (star_one ℂ) (star_zero Point)) ih

theorem reflects_profile_coeff (n : Nat) {F : Profile} (h : Reflects F) :
    Reflects (profileCoeff F n) := by
  intro z
  have he := reflects_normal n h ((0:ℂ),z)
  have hp : star ((0:ℂ),z) = ((0:ℂ),star z) := Prod.ext (star_zero ℂ) rfl
  rw [hp] at he
  change normalD n F (0,star z) / _ = _
  simpa [profileCoeff,star_div₀] using congrArg (fun w => w/(n.factorial:ℂ)) he

private theorem eval_reflects (ext : Ext) (P : Expr) (U : Coefficients) (n : Nat)
    (h : ∀ f ∈ leaves P, ∀ k, Reflects (ext f k))
    (hU : ∀ k ≤ n, ∀ i, Reflects (U k i)) : Reflects (eval ext U P n) := by
  classical
  induction P generalizing n with
  | known f => exact h _ (Finset.mem_singleton_self _) n
  | var i => exact hU _ le_rfl i
  | dx i a ih => exact reflects_angular _ (ih _ h hU)
  | neg a ih => intro z; simpa [eval] using congrArg Neg.neg (ih _ h hU z)
  | add a b ia ib =>
    intro z
    have ha := ia n (fun f hf => h _ (Finset.mem_union_left _ hf)) hU z
    have hb := ib n (fun f hf => h _ (Finset.mem_union_right _ hf)) hU z
    simp [eval,ha,hb]
  | mul a b ia ib =>
    intro z
    simp only [eval,star_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have ha := ia k (fun f hf => h _ (Finset.mem_union_left _ hf))
      (fun j hj => hU j (hj.trans hkn)) z
    have hb := ib (n-k) (fun f hf => h _ (Finset.mem_union_right _ hf))
      (fun j hj => hU j (hj.trans (Nat.sub_le _ _))) z
    rw [ha,hb,star_mul']

theorem series_reflects (d : Background) (ini : Slot → Field)
    (hI : ∀ i, Reflects (ini i)) (hF : ∀ i f, f ∈ leaves (rhs d i) → Reflects f) :
    ∀ n i, Reflects (series profileCoeff (rhs d) ini n i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    cases n with
    | zero => exact hI i
    | succ n =>
      rw [series_succ]
      intro z
      have he := eval_reflects profileCoeff (rhs d i) _ n
        (fun f hf k => reflects_profile_coeff k (hF i f hf))
        (fun k hk => ih k (Nat.lt_succ_of_le hk)) z
      simp [he,star_div₀]

def canonical (d : Background) (ini : Slot → Field) (t : ℂ) (i : Slot) :=
  total (fun n => series profileCoeff (rhs d) ini n i) t

theorem canonical_reflects (d : Background) (ini : Slot → Field)
    (hI : ∀ i, Reflects (ini i)) (hF : ∀ i f, f ∈ leaves (rhs d i) → Reflects f)
    (t : ℂ) (i : Slot) (z : Point) :
    canonical d ini (star t) i (star z) = star (canonical d ini t i z) := by
  unfold canonical total
  change _ = (starRingEnd ℂ) (∑' n, _)
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  dsimp only
  rw [series_reflects d ini hI hF n i z]
  simp
end Treelabs.Cauchy
