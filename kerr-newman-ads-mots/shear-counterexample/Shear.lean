import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
namespace Treelabs.ChargedShear
/-- AdS radius one, Boyer–Lindquist rotation 1/4, charge parameter 5/8,
mass parameter 25/32. The radial horizon polynomial is Δ. -/
noncomputable def delta (r : ℝ) : ℝ := (r^2 + (1/4)^2)*(1+r^2) - 2*(25/32)*r + (5/8)^2
theorem extremal_radial (r : ℝ) :
    delta r = (r-1/2)^2*(r^2+r+29/16) := by unfold delta; ring

/-- Physical R²=A/(4π), total charge and total angular momentum, with Λ=-3. -/
theorem charged_rotating_saturation :
    let a : ℝ := 1/4
    let r : ℝ := 1/2
    let Xi := 1-a^2
    let areaRadiusSq := (r^2+a^2)/Xi
    let Q := (5/8)/Xi
    let J := a*(25/32)/Xi^2
    let μ := 3*areaRadiusSq
    let q := Q^2/areaRadiusSq
    areaRadiusSq = 1/3 ∧ Q = 2/3 ∧ J = 2/9 ∧
      (2*J/areaRadiusSq)^2 = (1+μ-q)*(1+μ/3+q) := by norm_num

/-- In an orthonormal frame with the latitude differential (d,0), the
trace-free part of dx ⊗ dx has diagonal (d²/2,-d²/2). -/
theorem latitude_shear (d : ℝ) (hd : d ≠ 0) :
    d^2/2 + (-(d^2/2)) = 0 ∧
      (d^2/2)^2 + (-(d^2/2))^2 = d^4/2 ∧ 0 < d^4/2 := by
  refine ⟨by ring, by ring, div_pos ?_ (by norm_num)⟩
  simpa [← pow_mul] using pow_pos (sq_pos_of_ne_zero hd) 2
/-- Algebraic normal form of the Hamiltonian, normal momentum, and tangential
momentum constraints in the analytic spacelike collar. R2 is the leaf scalar
curvature and A2,w2,T2 are contractions with its metric. -/
theorem collar_constraint_normal_form
    (R2 A2 H c τ w2 T2 Λ E B divw AT grad divT w dH dτ dw : ℝ) :
    (R2 - A2 - H^2 - 2*dH + (c+τ)^2 - (c^2 + 2*w2 + T2) = 2*Λ + 2*(E^2+B^2) ∧
     divw + H*c - AT - dτ = 0 ∧ dw + divT + H*w - grad = 0) ↔
    (2*dH = R2 - A2 - H^2 + (c+τ)^2 - c^2 - 2*w2 - T2 - 2*Λ - 2*(E^2+B^2) ∧
     dτ = divw + H*c - AT ∧ dw = grad - divT - H*w) := by
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

end Treelabs.ChargedShear
#print axioms Treelabs.ChargedShear.extremal_radial
#print axioms Treelabs.ChargedShear.charged_rotating_saturation
#print axioms Treelabs.ChargedShear.latitude_shear
#print axioms Treelabs.ChargedShear.collar_constraint_normal_form
