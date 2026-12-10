module
public import KerrNewmanAdSMOTS.TubeDifferential
/-! An ambient metric germ in a tube about a two-parameter family of
spacelike cuts. The metric is prescribed on the central leaf and the
outgoing normal is null and orthogonal on the cuts. All normal and
tangential derivatives used by the focusing identity are extracted here. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.TubeMetric
open Real Filter TubeDifferential TubeCurvature
open scoped Topology ContDiff

def leaf (h b : ℝ → ℝ) (i j : Nat) : ℝ → ℝ :=
  if i=0 ∧ j=1 then b else if i=2 ∧ j=2 then h⁻¹ else if i=3 ∧ j=3 then h else 0

structure Metric where
  component : Nat → Nat → V → ℝ
  regular : ∀ i j, ContDiffAt ℝ 2 (component i j) 0
  h : ℝ → ℝ
  b : ℝ → ℝ
  hreg : ContDiffAt ℝ 2 h 0
  breg : ContDiffAt ℝ 2 b 0
  h0 : h 0=1
  b0 : b 0=1
  central : ∀ i j, i ≤ j →
    (component i j ∘ proj 2) =ᶠ[𝓝 0] (fun p : V => leaf h b i j (p 2))
  normal : ∀ j, j≠1 → (component 0 j ∘ proj 1) =ᶠ[𝓝 0] (fun _ => 0)

namespace Metric
variable (M : Metric)
def g (i j : Nat) := M.component (min i j) (max i j)
def d (k i j : Nat) := coordD (M.g i j) k 0
def e (k l i j : Nat) := coordD (coordD (M.g i j) l) k 0
def corner : Corner := {
  h₁ := deriv M.h 0, h₂ := deriv (deriv M.h) 0
  lapse₁ := deriv M.b 0, lapse₂ := deriv (deriv M.b) 0
  first := fun k i j => coordD (M.component i j) k 0
  second := fun k l i j => coordD (coordD (M.component i j) l) k 0 }

private theorem reciprocal (f : ℝ → ℝ) (reg : ContDiffAt ℝ 2 f 0) (h0 : f 0=1) :
    deriv f⁻¹ 0= -deriv f 0 ∧ deriv (deriv f⁻¹) 0=2*(deriv f 0)^2-deriv (deriv f) 0 := by
  have ne : f 0 ≠ 0 := h0.trans_ne one_ne_zero
  have hd := (reg.differentiableAt (by decide)).hasDerivAt
  have hn := reg.continuousAt.eventually_ne ne
  have e : deriv f⁻¹ =ᶠ[𝓝 0] (fun x => -deriv f x/(f x)^2) := by
    filter_upwards [reg.eventually (by decide),hn] with x hx hnx
    exact ((hx.differentiableAt (by decide)).hasDerivAt.inv hnx).deriv
  have hd' := ((reg.derivWithin (by decide) : ContDiffAt ℝ 1 (deriv f) 0).differentiableAt (by decide)).hasDerivAt
  have quot := (hd'.neg.div (hd.pow 2) (pow_ne_zero 2 ne)).deriv
  constructor
  · simpa [h0] using (hd.inv ne).deriv
  · rw [e.deriv_eq]; convert quot using 1; simp [h0]; ring

private theorem leaf_reg (i j : Nat) : ContDiffAt ℝ 2 (leaf M.h M.b i j) 0 := by
  unfold leaf; split_ifs
  · exact M.breg
  · exact M.hreg.inv (M.h0.trans_ne one_ne_zero)
  · exact M.hreg
  · exact contDiffAt_const

private theorem leaf_derivatives (i j : Nat) :
    deriv (leaf M.h M.b i j) 0=leafFirst M.corner i j ∧
    deriv (deriv (leaf M.h M.b i j)) 0=leafSecond M.corner i j := by
  unfold leaf leafFirst leafSecond
  split_ifs <;> first | exact reciprocal M.h M.hreg M.h0 | exact ⟨rfl,rfl⟩ | simp

theorem metric_value (i j : Nat) :
    M.g i j 0=leaf M.h M.b (min i j) (max i j) 0 := by
  simpa only [g, Function.comp_apply,map_zero,Pi.zero_apply] using
    (M.central (min i j) (max i j) (min_le_max)).self_of_nhds

theorem first_eq : M.d=first M.corner := by
  funext k i j
  let a := min i j; let b := max i j
  have ab : a ≤ b := min_le_max
  change coordD (M.component a b) k 0=_
  unfold first
  change _=if k≥2 then (if k=2 then leafFirst M.corner a b else 0) else
    if k=1 ∧ a=0 ∧ b≠1 then 0 else M.corner.first k a b
  split_ifs with hk hk2 hn
  · rw [slice_first hk (M.regular a b) (M.central a b ab),
      of_height (p:=0) ((M.leaf_reg a b).differentiableAt (by decide)),ite_eq_left hk2]
    exact (M.leaf_derivatives a b).1
  · rw [slice_first hk (M.regular a b) (M.central a b ab),
      of_height (p:=0) ((M.leaf_reg a b).differentiableAt (by decide)),ite_eq_right hk2]
  · rw [hn.2.1]; rw [slice_first (n:=1) (by omega) (M.regular 0 b) (M.normal b hn.2.2)]
    simp [coordD]
  · rfl

theorem second_eq : M.e=second M.corner := by
  funext k l i j
  let a := min i j; let b := max i j
  let u := min k l; let v := max k l
  have ab : a ≤ b := min_le_max
  have uv : u ≤ v := min_le_max
  have order : M.e k l i j=coordD (coordD (M.component a b) v) u 0 := by
    by_cases kl : k ≤ l
    · simp [e,g,a,b,u,v,kl]
    · simpa [e,g,a,b,u,v,le_of_not_ge kl] using second_swap (M.regular a b) k l
  rw [order]
  change _=if u≥2 then (if u=2 ∧ v=2 then leafSecond M.corner a b else 0) else
    if u=1 ∧ a=0 ∧ b≠1 then 0 else M.corner.second u v a b
  split_ifs with hu h2 hn
  · rw [slice_second hu (hu.trans uv) (M.regular a b) (M.central a b ab),
      second_height (M.leaf_reg a b),ite_eq_left h2]
    exact (M.leaf_derivatives a b).2
  · rw [slice_second hu (hu.trans uv) (M.regular a b) (M.central a b ab),
      second_height (M.leaf_reg a b),ite_eq_right h2]
  · rw [hn.2.1,slice_second (n:=1) (by omega) (by omega) (M.regular 0 b) (M.normal b hn.2.2)]
    have z : coordD (fun _ : V => (0:ℝ)) v = fun _ => 0 := by funext p; simp [coordD]
    rw [z]; simp [coordD]
  · rfl

end Metric
end KerrNewmanAdSMOTS.TubeMetric
