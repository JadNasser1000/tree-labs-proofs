import SeedReality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Treelabs.SeedCharts
open Metric Treelabs.Cauchy Treelabs.CollarProgram Treelabs.Nagumo
set_option maxHeartbeats 1200000

/-- Uniqueness of the scalar transport equation on the normal disk, using
an integrating factor and the ordinary mean-value theorem. -/
theorem transport_factor {u H f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε) (a : ℂ)
    (u0 : u 0 = 0)
    (du : ∀ t ∈ ball (0:ℂ) ε, HasDerivAt u (H t/2) t)
    (df : ∀ t ∈ ball (0:ℂ) ε, HasDerivAt f (a*H t*f t) t) :
    ∀ t ∈ ball (0:ℂ) ε, f t = f 0*Complex.exp (2*a*u t) := by
  let g (t : ℂ) := f t*Complex.exp (-(2*a)*u t)
  have dg (t) (ht : t ∈ ball (0:ℂ) ε) : HasDerivAt g 0 t := by
    apply ((df t ht).mul (((du t ht).const_mul (-(2*a))).cexp)).congr_deriv
    ring
  have hc : (ball (0:ℂ) ε).EqOn g (fun _ => f 0) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) ε).isPreconnected
      (fun t ht => (dg t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
      (fun t ht => (dg t ht).deriv.trans (hasDerivAt_const t (f 0)).deriv.symm)
      (mem_ball_self hε) (by simp [g,u0])
  intro t ht
  have hh := congrArg (fun z => z*Complex.exp (2*a*u t)) (hc ht)
  simpa [g,mul_assoc,← Complex.exp_add,neg_mul] using hh

/-- On the actual chart solution, the conformal metric factor and its
reciprocal are exponentials of u. The two Maxwell fields are the initial
fluxes scaled by inverse area. -/
theorem seed_gauge_transport (north : Bool) (y : I → ℝ) :
    let U := canonical (prescribed north y) (seedCorner north y)
    ∃ r > 0, ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → ∀ z : Point, ‖z‖ < r →
      U t .z z = Complex.exp (2*U t .u z) ∧
      U t .v z = Complex.exp (-(2*U t .u z)) ∧
      U t .e z = electric north (shift y z)*Complex.exp (-(2*U t .u z)) ∧
      U t .b z = magnetic north (shift y z)*Complex.exp (-(2*U t .u z)) := by
  dsimp only
  let d := prescribed north y
  let ini := seedCorner north y
  let U := canonical d ini
  obtain ⟨r,hr,ε,hε,u,hu,hi,hd⟩ := seed_chart_collar north y
  subst u
  change ∀ t, ‖t‖ < ε → ∀ i z, ‖z‖ < r →
    HasDerivAt (fun w => U w i z) (lookup id (U t) t (rhs d i) z) t at hd
  refine ⟨r,hr,ε,hε,?_⟩
  intro t ht z hz
  have du (w : ℂ) (hw : w ∈ ball (0:ℂ) ε) :
      HasDerivAt (fun s => U s .u z) (U w .h z/2) w := by
    apply (hd w (by simpa using hw) .u z hz).congr_deriv
    change ((1/2:ℝ):ℂ)*U w .h z = U w .h z / 2
    push_cast; ring
  have run (i : Slot) (a : ℂ)
      (eqn : ∀ w, lookup id (U w) w (rhs d i) z = a*U w .h z*U w i z) :=
    transport_factor (f := fun s => U s i z) hε a (hi .u z hz) du
      (fun w hw => (hd w (by simpa using hw) i z hz).congr_deriv (eqn w))
      t (by simpa using ht)
  have h1 := run .z 1 (fun w => by change (U w .h z * U w .z z) = _; ring)
  have h2 := run .v (-1) (fun w => by change -(U w .h z * U w .v z) = _; ring)
  have h3 := run .e (-1) (fun w => by change -(U w .h z * U w .e z) = _; ring)
  have h4 := run .b (-1) (fun w => by change -(U w .h z * U w .b z) = _; ring)
  have hi' (i) : U 0 i z = seedCorner north y i z := hi i z hz
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | simpa only [hi',seedCorner,mul_one,mul_neg_one,neg_mul,one_mul] using h1 | simpa only [hi',seedCorner,mul_neg_one,neg_mul,one_mul] using h2 | simpa only [hi',seedCorner,mul_neg_one,neg_mul] using h3 | simpa only [hi',seedCorner,mul_neg_one,neg_mul] using h4
end Treelabs.SeedCharts
