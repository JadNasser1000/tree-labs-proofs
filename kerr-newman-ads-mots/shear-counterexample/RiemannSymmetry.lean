import Bianchi

noncomputable section
namespace Treelabs.Curvature
open Treelabs.AnalyticGerms
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
private theorem twice_half : half+half=1 := by
  change scalar ((1/2:ℂ)+1/2) = scalar 1
  norm_num

def lowerMatrix (g : Tensor2) (j : Index) : Tensor2 := Matrix.of fun a k => lower g a j k
private theorem conn (g inv : Tensor2) (a : Index) : connection g inv a = inv * lowerMatrix g a := rfl
private theorem lower_sum (g : Tensor2) (hg : g.transpose = g) (a i j : Index) :
    lower g i a j + lower g j a i = coordD a (g i j) := by
  have s (i j) : g j i = g i j := congrArg (fun M : Tensor2 => M i j) hg
  simp only [lower,s i j,s i a,s j a]
  linear_combination (coordD a (g i j))*twice_half

/-- The coordinate connection constructed from a symmetric metric and its
inverse differentiates the covariant metric to zero. -/
theorem metric_compatible (g inv : Tensor2) (hg : g.transpose = g) (hi : g*inv=1) (a : Index) :
    md a g = (connection g inv a).transpose*g + g*(connection g inv a) := by
  have h : g*connection g inv a = lowerMatrix g a := by rw [conn,← Matrix.mul_assoc,hi,Matrix.one_mul]
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,hg] at ht
  rw [ht,h]
  apply Matrix.ext; intro i j
  exact ((lower_sum g hg a i j).symm.trans (add_comm _ _))

private theorem matrix_product (a : Index) (M N : Tensor2) :
    md a (M*N) = md a M*N+M*md a N := by
  apply Matrix.ext; intro i j
  simp only [md,coordD,Matrix.mul_apply,Matrix.add_apply,d_sum,d_mul,Finset.sum_add_distrib]
private theorem matrix_add (a : Index) (M N : Tensor2) : md a (M+N) = md a M + md a N := by
  apply Matrix.ext; intro i j; exact d_add _ _ _
private theorem matrix_comm (a b : Index) (M : Tensor2) : md a (md b M) = md b (md a M) := by
  apply Matrix.ext; intro i j; exact commute _ _ _
private theorem matrix_transpose (a : Index) (M : Tensor2) : md a M.transpose = (md a M).transpose := rfl

theorem curvature_skew (Γ : Index → Tensor2) (g : Tensor2)
    (metricity : ∀ a, md a g = (Γ a).transpose*g + g*Γ a) (a b : Index) :
    (riemann Γ a b).transpose*g + g*riemann Γ a b = 0 := by
  have hh := matrix_comm a b g
  rw [metricity b,metricity a,matrix_add,matrix_add] at hh
  simp only [matrix_product,matrix_transpose,metricity] at hh
  simp only [riemann,bracket,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul]
  have he := sub_eq_zero.mpr hh
  convert he using 1; noncomm_ring

/-- First Bianchi identity in a coordinate frame, by torsion freeness. -/
theorem cyclic (Γ : Index → Tensor2) (h : ∀ a b k, Γ a k b = Γ b k a)
    (i j a b : Index) :
    riemann Γ a b i j + riemann Γ b j i a + riemann Γ j a i b = 0 := by
  simp only [riemann,bracket,md,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply]
  have cancel : (∑ k, Γ a i k * Γ b k j) - (∑ k, Γ b i k * Γ a k j) +
      ((∑ k, Γ b i k * Γ j k a) - (∑ k, Γ j i k * Γ b k a)) +
      ((∑ k, Γ j i k * Γ a k b) - (∑ k, Γ a i k * Γ j k b)) = 0 := by
    simp_rw [h b j,h a j,h a b]; ring
  rw [h b j i,h a j i,h a b i]
  linear_combination cancel

def loweredR (g : Tensor2) (Γ : Index → Tensor2) (i j a b : Index) := (g*riemann Γ a b) i j

theorem lower_symmetries (g inv : Tensor2) (hg : g.transpose=g) (hi : g*inv=1) :
    let Γ := connection g inv
    let R := loweredR g Γ
    (∀ i j a b, R i j a b = -R i j b a) ∧
    (∀ i j a b, R i j a b = -R j i a b) ∧
    (∀ i j a b, R i j a b + R i a b j + R i b j a = 0) ∧
    ∀ i j a b, R i j a b = R a b i j := by
  let Γ := connection g inv
  let R := loweredR g Γ
  have hs (a b k) : Γ a k b = Γ b k a := by
    unfold Γ connection; apply Finset.sum_congr rfl
    intro l _; simp only [lower,show g a b=g b a from (congrArg (fun M : Tensor2 => M a b) hg).symm]; ring
  have last (i j a b) : R i j a b = -R i j b a := by
    change (g * riemann Γ a b) i j = -(g * riemann Γ b a) i j
    rw [antisymmetric Γ a b,Matrix.mul_neg]; rfl
  have left (i j a b) : R i j a b = -R j i a b := by
    have t := curvature_skew Γ g (metric_compatible g inv hg hi) a b
    have ht : (g*riemann Γ a b).transpose = (riemann Γ a b).transpose*g := by rw [Matrix.transpose_mul,hg]
    rw [← ht] at t
    exact eq_neg_of_add_eq_zero_left (congrArg (fun M : Tensor2 => M j i) t)
  have cyc (i j a b) : R i j a b + R i a b j + R i b j a = 0 := by
    change (g * riemann Γ a b) i j + (g * riemann Γ b j) i a + (g * riemann Γ j a) i b = 0
    simp only [Matrix.mul_apply,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _; rw [← mul_add,← mul_add,cyclic Γ hs,mul_zero]
  refine ⟨last,left,cyc,?_⟩
  intro i j a b
  have c1 := cyc i j a b
  have c2 := cyc j i a b
  have c3 := cyc a b i j
  have c4 := cyc b a i j
  rw [left j i a b] at c2
  rw [left b a i j] at c4
  rw [left a i j b,left a j b i,last i a j b,last j a b i] at c3
  rw [left b i j a,left b j a i,last i b j a,last j b a i] at c4
  have two : (2:A)*(R i j a b-R a b i j)=0 := by
    rw [last j a i b] at c3
    rw [last i b a j] at c4
    linear_combination c1-c2-c3+c4
  have hhalf : half*(2:A)=1 := by rw [mul_two,twice_half]
  calc
    _ = R a b i j + half*((2:A)*(R i j a b-R a b i j)) := by rw [← mul_assoc,hhalf,one_mul]; ring
    _ = _ := by rw [two,mul_zero,add_zero]
end Treelabs.Curvature
