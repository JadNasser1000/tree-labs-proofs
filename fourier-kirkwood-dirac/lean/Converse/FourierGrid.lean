module
public import Converse.PacketCover
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
@[expose] public section

noncomputable section
open scoped Classical
namespace Spriet.Converse
open Eq12
abbrev Grid (p q : ℕ) := Multiplicative (ZMod p × ZMod q)
namespace Grid
variable {p q : ℕ} [NeZero p] [NeZero q]

def point (a : ZMod p) (b : ZMod q) : Grid p q := Multiplicative.ofAdd (a,b)

def chi (c : ZMod p) (d : ZMod q) : Grid p q →* Circle where
  toFun g := AddChar.zmod p c g.toAdd.1 * AddChar.zmod q d g.toAdd.2
  map_one' := by change AddChar.zmod p c 0 * AddChar.zmod q d 0 = _; simp
  map_mul' := by
    intro x y
    change AddChar.zmod p c (x.toAdd.1+y.toAdd.1) * AddChar.zmod q d (x.toAdd.2+y.toAdd.2) = _
    rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    ac_rfl

theorem all_characters (γ : Grid p q →* Circle) : ∃ c d, γ = chi c d := by
  let e := fun (n : ℕ) [NeZero n] => (AddChar.zmodAddEquiv (n := n)).trans AddChar.circleEquivComplex.symm
  have value (n : ℕ) [NeZero n] (x : ZMod n) : e n x = AddChar.zmod n x := by simp [e]
  let α : AddChar (ZMod p) Circle :=
    { toFun := fun a => γ (point a (0 : ZMod q))
      map_zero_eq_one' := γ.map_one
      map_add_eq_mul' := fun a b => by
        have h := γ.map_mul (point a 0) (point b 0)
        simpa [point,← ofAdd_add] using h }
  let β : AddChar (ZMod q) Circle :=
    { toFun := fun b => γ (point (0 : ZMod p) b)
      map_zero_eq_one' := γ.map_one
      map_add_eq_mul' := fun a b => by
        have h := γ.map_mul (point 0 a) (point 0 b)
        simpa [point,← ofAdd_add] using h }
  obtain ⟨c,hc⟩ := (e p).surjective α
  obtain ⟨d,hd⟩ := (e q).surjective β
  rw [value] at hc hd
  refine ⟨c,d,?_⟩
  apply MonoidHom.ext
  intro x
  change γ x = AddChar.zmod p c x.toAdd.1 * AddChar.zmod q d x.toAdd.2
  rw [hc,hd]
  change γ x = γ (point x.toAdd.1 0) * γ (point 0 x.toAdd.2)
  rw [← map_mul]
  apply congrArg γ
  simp [point,← ofAdd_add]

def score (w : ZMod p → ZMod q → ZMod p → ZMod q → ℝ) : FinOp (Grid p q) →L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (FinOp (Grid p q)) := Module.Finite.trans ℂ _
  exact LinearMap.toContinuousLinearMap
    { toFun := fun B => ∑ a, ∑ b, ∑ c, ∑ d, w a b c d * (finiteKD B (point a b) (chi c d)).re
      map_add' := by
        intro B D
        simp only [finiteKD,add_apply,inner_add_right,mul_add,Complex.add_re,Finset.sum_add_distrib]
      map_smul' := by
        intro r B
        have e (x) (γ : Grid p q →* Circle) : finiteKD (r • B) x γ = (r : ℂ) * finiteKD B x γ := by
          simpa only [Fintype.sum_unique] using finiteKD_sum (fun _ : Unit => r) (fun _ => B) x γ
        simp only [e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
          RingHom.id_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm] }

/-- Direct formula for the score of any packet in the two-factor Fourier grid. -/
theorem packet_score (w : ZMod p → ZMod q → ZMod p → ZMod q → ℝ)
    (H : Subgroup (Grid p q)) (s : Grid p q) (γ : Grid p q →* Circle) :
    score w (packetProjector H s γ) = ∑ a, ∑ b, ∑ c, ∑ d,
      if s⁻¹*point a b ∈ H ∧ chi c d * γ⁻¹ ∈ annihilator H then w a b c d / (p*q : ℕ) else 0 := by
  change (∑ a, ∑ b, ∑ c, ∑ d, _ * (finiteKD _ _ _).re) = _
  simp_rw [packet_symbol]
  have hcard : Fintype.card (Grid p q) = p*q := by simp [Grid]
  simp [hcard,apply_ite,div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv]
end Grid
end Spriet.Converse
