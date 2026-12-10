module
public import KerrNewmanAdSMOTS.TubeMetric
/-! First variation of the trace of the outgoing second form, computed
from a smooth ambient metric rather than supplied as frame identities. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.TubeMetric
open Real Filter TubeDifferential TubeCurvature
open scoped Topology ContDiff

def ray (i : Nat) (s : ℝ) : V := s • axis i

theorem line_derivative {f : V → ℝ} (hf : DifferentiableAt ℝ f 0) (i : Nat) :
    HasDerivAt (f ∘ ray i) (coordD f i 0) 0 := by
  have h : HasDerivAt (ray i) (axis i) 0 := by
    exact (show HasDerivAt (ContinuousLinearMap.toSpanSingleton ℝ (axis i)) _ 0 from
      (ContinuousLinearMap.toSpanSingleton ℝ (axis i)).hasFDerivAt.hasDerivAt) |>.congr_deriv (by simp)
  simpa [ray,coordD] using hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp [ray])

namespace Metric
variable (M : Metric)
def q (i j : Nat) := M.g i j ∘ ray 1
def bv (i j : Nat) := coordD (M.g i j) 0 ∘ ray 1
def theta (s : ℝ) :=
  (M.q 3 3 s*M.bv 2 2 s-2*M.q 2 3 s*M.bv 2 3 s+M.q 2 2 s*M.bv 3 3 s)/
    (2*(M.q 2 2 s*M.q 3 3 s-(M.q 2 3 s)^2))

def rotation (i : Nat) (p : V) :=
  (coordD (M.g 0 1) i p+coordD (M.g 1 i) 0 p-coordD (M.g 0 i) 1 p)/(2*M.g 0 1 p)

theorem contraction_at (i : Nat) : M.rotation i 0 = gamma M.d 1 i 0 := by
  have unit : M.g 0 1 0=1 := (M.metric_value 0 1).trans M.b0
  rw [rotation,unit]; simp [gamma,d,g,min_comm,max_comm]

theorem theta_deriv : HasDerivAt M.theta (expansionRate M.d M.e) 0 := by
  have dq (i j : Nat) : HasDerivAt (M.q i j) (M.d 1 i j) 0 :=
    line_derivative ((M.regular _ _).differentiableAt (by decide)) _
  have db (i j : Nat) : HasDerivAt (M.bv i j) (M.e 1 0 i j) 0 :=
    line_derivative ((partial_reg (M.regular _ _) 0).differentiableAt (by decide)) _
  have q0 (i j : Nat) : M.q i j 0=leaf M.h M.b (min i j) (max i j) 0 := by
    simpa [q,ray] using M.metric_value i j
  have b0 (i j : Nat) : M.bv i j 0=M.d 0 i j := by simp [bv,ray,d]
  have a : M.q 2 2 0=1 := by simp [q0,leaf,M.h0]
  have b : M.q 2 3 0=0 := by simp [q0,leaf]
  have c : M.q 3 3 0=1 := by simp [q0,leaf,M.h0]
  have num := (((dq 3 3).mul (db 2 2)).sub (((dq 2 3).const_mul 2).mul (db 2 3))).add ((dq 2 2).mul (db 3 3))
  have den := (((dq 2 2).mul (dq 3 3)).sub ((dq 2 3).pow 2)).const_mul 2
  have nz : 2*(M.q 2 2 0*M.q 3 3 0-M.q 2 3 0^2)≠0 := by rw [a,b,c]; norm_num
  convert num.div den nz using 1
  · rfl
  · simp only [expansionRate,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,a,b,c,b0]
    ring

theorem theta_zero : M.theta 0=expansion M.d := by
  unfold theta q bv ray expansion
  simp only [Function.comp_apply,zero_smul,M.metric_value]
  norm_num [leaf,M.h0,d]

private theorem rot_line (i k : Nat) : HasDerivAt (M.rotation i ∘ ray k)
    (((M.e k i 0 1+M.e k 0 1 i-M.e k 1 0 i)*2-
    (M.d i 0 1+M.d 0 1 i-M.d 1 0 i)*(2*M.d k 0 1))/4) 0 := by
  have d1 (a b : Nat) : HasDerivAt (M.g a b ∘ ray k) (M.d k a b) 0 :=
    line_derivative ((M.regular _ _).differentiableAt (by decide)) _
  have d2 (l a b : Nat) : HasDerivAt (coordD (M.g a b) l ∘ ray k) (M.e k l a b) 0 :=
    line_derivative ((partial_reg (M.regular _ _) l).differentiableAt (by decide)) _
  have n := ((d2 i 0 1).add (d2 0 1 i)).sub (d2 1 0 i)
  have den := (d1 0 1).const_mul 2
  have v : (M.g 0 1 ∘ ray k) 0=1 := by simp [ray,M.metric_value,leaf,M.b0]
  convert n.div den (by change 2*((M.g 0 1 ∘ ray k) 0)≠0; rw [v]; norm_num) using 1
  · rfl
  · simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,ray,zero_smul] at v ⊢
    simp only [v, mul_one, d]; ring

theorem rotation_values : M.rotation 2 0=omegaX M.corner ∧ M.rotation 3 0=omegaAngle M.corner := by
  rw [M.contraction_at,M.contraction_at,M.first_eq]
  constructor <;> norm_num [gamma,first,leafFirst,omegaX,omegaAngle,Nat.min_def,Nat.max_def]

theorem rotation_derivatives : deriv (M.rotation 2 ∘ ray 2) 0=omegaX' M.corner ∧
    deriv (M.rotation 3 ∘ ray 3) 0=omegaAngle' M.corner := by
  rw [(rot_line M 2 2).deriv,(rot_line M 3 3).deriv,M.first_eq,M.second_eq]
  constructor <;> norm_num [first,second,leafFirst,leafSecond,omegaX',omegaX,omegaAngle',Nat.min_def,Nat.max_def] <;> ring

/-- The full geometric focusing identity for actual differentiable metric
components in a tube. Einstein curvature is evaluated directly on those
same components. -/
theorem focusing (mots : M.theta 0=0) :
    HasDerivAt M.theta (-(deriv (deriv M.b) 0+deriv M.h 0*deriv M.b 0)+
    2*M.rotation 2 0*deriv M.b 0 + (-deriv (deriv M.h) 0/2-
    (M.rotation 2 0)^2-(M.rotation 3 0)^2+(deriv M.h 0*M.rotation 2 0+
    deriv (M.rotation 2 ∘ ray 2) 0+deriv (M.rotation 3 ∘ ray 3) 0)-
    normalEinstein M.d M.e)) 0 := by
  have zero := M.theta_zero.symm.trans mots
  rw [M.first_eq] at zero
  have h := M.theta_deriv
  rw [M.first_eq,M.second_eq,TubeCurvature.focusing M.corner zero] at h
  rw [M.rotation_values.1,M.rotation_values.2,M.rotation_derivatives.1,M.rotation_derivatives.2,M.first_eq,M.second_eq]
  exact h

end Metric
end KerrNewmanAdSMOTS.TubeMetric
