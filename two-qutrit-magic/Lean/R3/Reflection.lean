import R3.Small
open Finset ComplexConjugate
noncomputable section
namespace R3.Magic
abbrev QP := Point 3
abbrev Tuple4 := QP × QP × QP × QP
def conv2 (h : QP → ℂ) (t : QP) := ∑ x, h x * h (t-x)
lemma phase_add3 (x y b : QP) : phase (x+y) b = phase x b * phase y b := by
  rw [phase,phase,phase,← AddChar.map_add_eq_mul]
  congr 1
  simp only [dot,Prod.fst_add,Prod.snd_add]
  ring
lemma convolution_square (h : QP → ℂ) (b : QP) :
    ∑ t, conv2 h t * phase t b = (∑ x, h x * phase x b)^2 := by
  simp only [conv2,sq,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro y
  simp only [Equiv.coe_addLeft,add_sub_cancel_left,phase_add3]
  ring
def dif (f : QP → ℂ) (a x : QP) := conj (f x)*f (x+a)
theorem purity_conv (f : QP → ℂ) :
    purity f = ∑ a, energy (conv2 (dif f a)) := by
  have he (a : QP) : ∑ b, (‖amp f a b‖^2)^2 = (3:ℝ)^2*energy (conv2 (dif f a)) := by
    have hp := parseval (conv2 (dif f a))
    norm_num only [Nat.cast_ofNat] at hp
    rw [show (3:ℝ)^2 = 9 by norm_num, ← hp]
    apply sum_congr rfl
    intro b _
    rw [convolution_square, norm_pow]
    rfl
  unfold purity spectrum
  rw [Fintype.sum_prod_type]
  simp only [he, ← mul_sum]
  norm_num

def prod4 (f : QP → ℂ) (q : Tuple4) := f q.1 * f q.2.1 * f q.2.2.1 * f q.2.2.2
def delta4 (i j k l : QP) := i+j-k-l
def shifted4 (q : Tuple4) : Tuple4 :=
  let i := q.1
  let j := q.2.1
  let k := q.2.2.1
  let l := q.2.2.2
  let a := delta4 i j k l
  (i+a,j+a,k-a,l-a)
lemma triple_zero3 (x : QP) : x+x+x=0 := by
  have h : ∀ y : QP, y+y+y=0 := by decide +kernel
  exact h x
def quartet : Tuple4 ≃ Tuple4 where
  toFun := fun ⟨a,t,x,y⟩ => (x+a,t-x+a,y,t-y)
  invFun := fun ⟨i,j,k,l⟩ => (-(delta4 i j k l),k+l,i+delta4 i j k l,k)
  left_inv := by
    rintro ⟨a,t,x,y⟩
    have h : delta4 (x+a) (t-x+a) y (t-y) = -a := by
      unfold delta4
      calc
        _ = (a+a+a)-a := by abel
        _ = -a := by rw [triple_zero3,zero_sub]
    simp only [h,neg_neg,add_neg_cancel_right]
    exact Prod.ext rfl (Prod.ext (by dsimp; abel) rfl)
  right_inv := by
    rintro ⟨i,j,k,l⟩
    have h : k+l-(i+delta4 i j k l) + -delta4 i j k l = j := by
      let d := delta4 i j k l
      calc
        _ = j-(d+d+d) := by unfold d delta4; abel
        _ = j := by rw [triple_zero3,sub_zero]
    simp [h]

theorem purity_four (f : QP → ℂ) :
    (purity f : ℂ) = ∑ q : Tuple4, prod4 f q * conj (prod4 f (shifted4 q)) := by
  rw [purity_conv]
  simp only [energy,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,conv2,
    map_sum,sum_mul,mul_sum]
  rw [← Equiv.sum_comp quartet]
  have hs (F : Tuple4 → ℂ) : (∑ q, F q) = ∑ a, ∑ t, ∑ x, ∑ y, F (a,t,x,y) := by
    simp only [Fintype.sum_prod_type]
  rw [hs]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hd : delta4 (x+a) (t-x+a) y (t-y) = -a := by
    unfold delta4
    calc
      _ = (a+a+a)-a := by abel
      _ = -a := by rw [triple_zero3,zero_sub]
  change _ = prod4 f (x+a,t-x+a,y,t-y) * conj (prod4 f (shifted4 (x+a,t-x+a,y,t-y)))
  simp only [shifted4,hd,add_neg_cancel_right,sub_neg_eq_add,prod4,dif,map_mul,
    starRingEnd_apply,star_star]
  ring
#print axioms purity_conv
#print axioms purity_four
end R3.Magic
