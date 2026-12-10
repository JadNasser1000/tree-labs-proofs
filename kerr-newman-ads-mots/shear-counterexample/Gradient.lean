import SeedReality

noncomputable section
namespace Treelabs.SeedCharts
open Metric Treelabs.Cauchy Treelabs.CollarProgram Treelabs.Nagumo
set_option maxHeartbeats 1600000

private theorem normal_const (n : Nat) (c : ℂ) :
    normalD (n+1) (fun _ => c) = 0 := by
  induction n with
  | zero => funext p; simp [normalD]
  | succ n ih =>
    funext p
    change fderiv ℂ (normalD (n+1) (fun _ => c)) p _ = 0
    rw [ih]; simp

private theorem coefficient_const (n : Nat) (c : ℂ) (z : Point) :
    profileCoeff (fun _ => c) n z = if n=0 then c else 0 := by
  cases n with
  | zero => simp [profileCoeff,normalD]
  | succ n => simp only [profileCoeff,normal_const,Pi.zero_apply,zero_div,Nat.succ_ne_zero,ite_false]

private theorem eval_half (V : Coefficients) (n : Nat) (P : Expr) (z : Point) :
    eval profileCoeff V (System.half ops * P) n z = (1/2:ℂ)*eval profileCoeff V P n z := by
  change ∑ k ∈ Finset.range (n+1), profileCoeff (fun _ => ((1/2:ℝ):ℂ)) k z *
    eval profileCoeff V P (n-k) z = _
  simp [coefficient_const,ite_mul]

/-- The extra covector is the actual angular differential of u in every
normal Taylor coefficient. No constraint-propagation assumption is used. -/
theorem seed_gradient_coefficient (north : Bool) (y : I → ℝ) (a : I) (n : Nat) :
    let V := series profileCoeff (rhs (prescribed north y)) (seedCorner north y)
    V n (.p a) = D a (V n .u) := by
  let d := prescribed north y
  let ini := seedCorner north y
  let V := series profileCoeff (rhs d) ini
  cases n with
  | zero =>
    change (fun _ : Point => (0:ℂ)) = D a (fun _ => 0)
    funext z; simp [D]
  | succ n =>
    change series _ _ _ (n+1) (.p a) = D a (series _ _ _ (n+1) .u)
    rw [series_succ,series_succ]
    let c : ℂ := (1/2)/((n:ℂ)+1)
    have hu : (fun z => eval profileCoeff V (rhs d .u) n z / ((n:ℂ)+1)) = c • V n .h := by
      funext z
      change eval profileCoeff V (System.half ops * Expr.var .h) n z / _ = c * V n .h z
      rw [eval_half]
      change (1/2:ℂ)*V n .h z/_ = c*V n .h z
      dsimp [c]; ring
    change (fun z => eval profileCoeff V (rhs d (.p a)) n z / _) = D a _
    rw [hu]
    funext z
    change eval profileCoeff V (System.half ops * (.dx a (.var .h))) n z / _ = fderiv ℂ (c • V n .h) z (axis a)
    rw [eval_half, fderiv_const_smul_field (𝕜 := ℂ) (f := V n .h) c]
    change (1/2:ℂ)*D a (V n .h) z/((n:ℂ)+1) = c*D a (V n .h) z
    dsimp [c]; ring

/-- The canonical sum is angularly differentiable. Its auxiliary covector
is precisely its angular gradient component on the whole smaller chart. -/
theorem seed_gradient (north : Bool) (y : I → ℝ) :
    let U := canonical (prescribed north y) (seedCorner north y)
    ∃ r > 0, ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → ∀ z : Point, ‖z‖ < r →
      (∀ i, DifferentiableAt ℂ (U t i) z) ∧ ∀ a, U t (.p a) z = D a (U t .u) z := by
  let d := prescribed north y
  let ini := seedCorner north y
  let V := series profileCoeff (rhs d) ini
  obtain ⟨hb,hi⟩ := prescribed_data_analytic north y
  obtain ⟨R,hR,K,hK,h1,hI,hF,_⟩ := input_cylinder d id ini hi (prescribed_rhs_analytic _ hb)
  obtain ⟨M,hM,L,hL,_,hU⟩ := formal_collar_bound d profileCoeff ini R K (1/R)
    h1 hK (by positivity) hI hF
  let r := R/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 2*r ≤ R := by dsimp [r]; linarith
  refine ⟨r,hr,r/(2*L),by positivity,?_⟩
  intro t ht z hz
  have ht' : ‖t‖*(L/r) < 1 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp ht
    field_simp; nlinarith [mul_nonneg (norm_nonneg t) hL.le]
  refine ⟨fun i => (angular_sum hr hrR hL.le hM.le (fun n => hU n i) t ht' z hz).differentiableAt,?_⟩
  intro a
  change total (fun n => V n (.p a)) t z = D a (total (fun n => V n .u) t) z
  rw [angular_component_sum hr hrR hL.le hM.le (fun n => hU n .u) t ht' z hz a]
  apply tsum_congr
  intro n
  dsimp only
  rw [show V n (.p a) = D a (V n .u) from seed_gradient_coefficient north y a n]
end Treelabs.SeedCharts
