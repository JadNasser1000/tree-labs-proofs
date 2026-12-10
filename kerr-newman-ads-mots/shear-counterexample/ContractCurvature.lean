import RiemannSymmetry
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
namespace Treelabs.Curvature
open Treelabs.AnalyticGerms
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
abbrev Four := Index → Index → Index → Index → A
abbrev Five := Index → Index → Index → Index → Index → A

def cov4 (Γ : Index → Tensor2) (T : Four) (e i j a b : Index) : A :=
  coordD e (T i j a b) - ∑ k, (Γ e k i * T k j a b + Γ e k j * T i k a b +
    Γ e k a * T i j k b + Γ e k b * T i j a k)
private theorem md_times (a : Index) (M N : Tensor2) :
    md a (M*N)=md a M*N + M*md a N := by
  apply Matrix.ext; intro i j
  simp only [md,coordD,Matrix.mul_apply,Matrix.add_apply,d_sum,d_mul,Finset.sum_add_distrib]

/-- Lowering the curvature commutes with its covariant derivative for the
metric connection. All four lower slots contribute connection terms. -/
theorem lower_covariant (Γ : Index → Tensor2) (g : Tensor2)
    (met : ∀ a, md a g=(Γ a).transpose*g + g*Γ a) (e i j a b : Index) :
    cov4 Γ (loweredR g Γ) e i j a b = (g*covTerm Γ e a b) i j := by
  let R := riemann Γ
  let L := fun a b => g*R a b
  have prod : md e (L a b) =
      (Γ e).transpose*(L a b) + (L a b)*Γ e + g*exteriorTerm Γ e a b := by
    dsimp only [L,R]
    rw [md_times,met]; unfold exteriorTerm bracket
    noncomm_ring
  let W : Tensor2 := Matrix.of fun m j => ∑ k, (Γ e k a*R k b m j + Γ e k b*R a k m j)
  have rearrange : (g*W) i j = ∑ k, (Γ e k a*L k b i j + Γ e k b*L a k i j) := by
    simp only [W,L,Matrix.mul_apply,Matrix.of_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _; ring
  have he := congrArg (fun M : Tensor2 => M i j) prod
  change coordD e (L a b i j) = (∑ k, Γ e k i*L a b k j) +
    (∑ k, L a b i k*Γ e k j) + (g*exteriorTerm Γ e a b) i j at he
  change coordD e (L a b i j) - (∑ k, (Γ e k i * L a b k j + Γ e k j * L a b i k +
    Γ e k a * L k b i j + Γ e k b * L a k i j)) = (g*(exteriorTerm Γ e a b - W)) i j
  rw [Matrix.mul_sub,Matrix.sub_apply,rearrange,he]
  simp only [Finset.sum_add_distrib]
  have h : (∑ k, L a b i k * Γ e k j) = ∑ k, Γ e k j * L a b i k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h]; ring

theorem covariant_symmetries (Γ : Index → Tensor2) (R : Four)
    (ha : ∀ i j a b, R i j a b = -R i j b a)
    (hb : ∀ i j a b, R i j a b = -R j i a b)
    (hp : ∀ i j a b, R i j a b = R a b i j) :
    let T := cov4 Γ R
    (∀ e i j a b, T e i j a b = -T e i j b a) ∧
    (∀ e i j a b, T e i j a b = -T e j i a b) ∧
    (∀ e i j a b, T e i j a b = T e a b i j) := by
  constructor
  · intro e i j a b; unfold cov4
    rw [ha i j a b]; simp only [coordD,d_neg]
    have s : (∑ k, (Γ e k i*R k j a b + Γ e k j*R i k a b + Γ e k a*R i j k b + Γ e k b*R i j a k)) =
        -(∑ k, (Γ e k i*R k j b a + Γ e k j*R i k b a + Γ e k b*R i j k a + Γ e k a*R i j b k)) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _
      rw [ha k j a b,ha i k a b,ha i j k b,ha i j a k]; ring
    rw [s]; ring
  constructor
  · intro e i j a b; unfold cov4
    rw [hb i j a b]; simp only [coordD,d_neg]
    have s : (∑ k, (Γ e k i*R k j a b + Γ e k j*R i k a b + Γ e k a*R i j k b + Γ e k b*R i j a k)) =
        -(∑ k, (Γ e k j*R k i a b + Γ e k i*R j k a b + Γ e k a*R j i k b + Γ e k b*R j i a k)) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _
      rw [hb k j a b,hb i k a b,hb i j k b,hb i j a k]; ring
    rw [s]; ring
  · intro e i j a b; unfold cov4; rw [hp i j a b]
    congr 1; apply Finset.sum_congr rfl; intro k _
    rw [hp k j a b,hp i k a b,hp i j k b,hp i j a k]; ring

/-- The fully contracted differential Bianchi identity in arbitrary
coordinates. The left summands contract to twice the Ricci divergence and
the last to the covariant derivative of scalar curvature. -/
theorem contracted_curvature (g inv : Tensor2) (gs : g.transpose=g) (isym : inv.transpose=inv)
    (gi : g*inv=1) (b : Index) :
    let T := cov4 (connection g inv) (loweredR g (connection g inv))
    2*(∑ r, ∑ v, ∑ u, ∑ a, inv r v*inv u a*T r u v a b) =
      ∑ u, ∑ a, ∑ v, ∑ r, inv u a*inv v r*T b u v a r := by
  let Γ := connection g inv
  let R := loweredR g Γ
  let T := cov4 Γ R
  have hs (i j) : inv j i = inv i j := congrArg (fun M : Tensor2 => M i j) isym
  obtain ⟨al,af,_,pair⟩ := lower_symmetries g inv gs gi
  obtain ⟨last,first,_⟩ := covariant_symmetries Γ R al af pair
  have cyc (e u v a b : Index) : T e u v a b + T a u v b e + T b u v e a = 0 := by
    dsimp only [T,R]
    simp only [lower_covariant Γ g (metric_compatible g inv gs gi)]
    have h := congrArg (fun M : Tensor2 => (g*M) u v) (metric_bianchi g inv (fun i j =>
      (congrArg (fun M : Tensor2 => M i j) gs).symm) e a b)
    simpa only [Matrix.mul_add,Matrix.mul_zero,Matrix.add_apply,Matrix.zero_apply] using h
  let W (u a v r : Index) := inv u a * inv v r
  let D := ∑ r, ∑ v, ∑ u, ∑ a, inv r v*inv u a*T r u v a b
  have C : ∑ u, ∑ a, ∑ v, ∑ r, W u a v r*(T r u v a b + T a u v b r + T b u v r a) = 0 := by
    simp only [cyc,mul_zero,Finset.sum_const_zero]
  have c₁ : (∑ u, ∑ a, ∑ v, ∑ r, W u a v r*T r u v a b) = D := by
    unfold D
    let F (u a v r : Index) := W u a v r*T r u v a b
    change (∑ u, ∑ a, ∑ v, ∑ r, F u a v r) = _
    calc
      _ = ∑ u, ∑ a, ∑ r, ∑ v, F u a v r := Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ u, ∑ r, ∑ a, ∑ v, F u a v r := Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ r, ∑ u, ∑ a, ∑ v, F u a v r := Finset.sum_comm
      _ = ∑ r, ∑ u, ∑ v, ∑ a, F u a v r := Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ r, ∑ v, ∑ u, ∑ a, F u a v r := Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro a _
        simp only [F,W,hs r v]; ring
  have c₂ : (∑ u, ∑ a, ∑ v, ∑ r, W u a v r*T a u v b r) = D := by
    unfold D
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro r _
    dsimp only [T,W]
    rw [first a u v b r,last a v u b r,hs a u,neg_neg]
  have c₃ : (∑ u, ∑ a, ∑ v, ∑ r, W u a v r*T b u v r a) =
      -(∑ u, ∑ a, ∑ v, ∑ r, W u a v r*T b u v a r) := by
    simp_rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro r _
    dsimp only [T]; rw [last b u v r a]; ring
  simp only [mul_add,Finset.sum_add_distrib,c₁,c₂,c₃] at C
  change 2*D = ∑ u, ∑ a, ∑ v, ∑ r, W u a v r*T b u v a r
  linear_combination C
end Treelabs.Curvature
