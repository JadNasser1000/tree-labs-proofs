import MaxwellField
import VolumeConnection

noncomputable section
namespace Treelabs.MaxwellCovariant
open Treelabs.AnalyticGerms Treelabs.Curvature Treelabs.SeedGeometry
open Treelabs.SeedCharts Treelabs.SpatialEinstein Treelabs.MaxwellField
open scoped BigOperators Matrix

theorem torsion_free (g v : Tensor2) (hg : g.transpose=g) (a b k : Index) :
    connection g v a k b = connection g v b k a := by
  apply Finset.sum_congr rfl; intro i _
  have h : g a b=g b a := (congrArg (fun M : Tensor2 => M a b) hg).symm
  simp only [lower,h]; ring

private theorem volume_product (w : A) (M : Tensor2) (e : Index) :
    md e (w • M) = coordD e w • M + w • md e M := by
  apply Matrix.ext; intro i j; exact d_mul _ _ _

private theorem differentiate_raised (g v : Tensor2) (Γ : Index → Tensor2)
    (gi : g*v=1) (ig : v*g=1) (met : ∀ e, md e g=(Γ e).transpose*g+g*Γ e)
    (F : Tensor2) (e : Index) :
    md e (v*F*v) = v*cov2 Γ F e*v - Γ e*(v*F*v) - (v*F*v)*(Γ e).transpose := by
  rw [dprod,dprod,dinverse g v Γ gi ig met]
  unfold cov2
  noncomm_ring

private theorem cancel_trace (Γ : Index → Tensor2) (tor : ∀ a b k, Γ a k b=Γ b k a)
    (U : Tensor2) (j : Index) :
    (∑ a, (Γ a).trace*U a j) = ∑ a, (Γ a*U) a j := by
  simp only [Matrix.trace,Matrix.diag_apply,Finset.sum_mul,Matrix.mul_apply]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro k _
  rw [tor k a a]

private theorem cancel_skew (Γ : Index → Tensor2) (tor : ∀ a b k, Γ a k b=Γ b k a)
    (U : Tensor2) (sk : U.transpose= -U) (j : Index) :
    (∑ a, (U*(Γ a).transpose) a j)=0 := by
  let S := ∑ a, ∑ k, U a k*Γ a j k
  have h : S= -S := by
    unfold S
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro k _
    rw [tor k a j,show U k a= -U a k from congrArg (fun M : Tensor2 => M a k) sk,neg_mul]
  have hh : half+half=1 := by change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
  change S=0
  calc S = (half+half)*S := by rw [hh,one_mul]
       _ = 0 := by linear_combination half*h

private theorem lower_div (v : Tensor2) (Γ : Index → Tensor2) (F : Tensor2) (j : Index) :
    (∑ e, (v*cov2 Γ F e*v) e j) = ∑ k, divergence v Γ F k*v k j := by
  unfold divergence
  simp only [Matrix.mul_apply,Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]

theorem seed_covariant_maxwell (n : Bool) (y : I → ℝ) :
    let u := state n y
    let g := block (G n y)
    let v := block (V n y)
    let Γ := connection g v
    let F := form u
    (∀ j, divergence v Γ F j=0) ∧ ∀ a b c,
      cov2 Γ F a b c+cov2 Γ F b c a+cov2 Γ F c a b=0 := by
  let w := state n y .volume
  let r := state n y .invVolume
  let g := block (G n y)
  let v := block (V n y)
  let Γ := connection g v
  let F := form (state n y)
  let U := v*F*v
  obtain ⟨hG,_,hI,hV,hJ⟩ := metric_facts n y
  have hs : g.transpose=g := block_sym _ hG
  have hv : v.transpose=v := block_sym _ hV
  have gi : g*v=1 := block_inv _ _ hI
  have ig : v*g=1 := block_inv _ _ hJ
  have tor (a b k : Index) : Γ a k b=Γ b k a := torsion_free g v hs a b k
  obtain ⟨hF,closed,_,dens⟩ := seed_maxwell_equations n y
  have anti (i j) : F j i= -F i j := congrArg (fun M : Tensor2 => M i j) hF
  constructor
  · have hh : U.transpose= -U := by
      simp only [U,Matrix.transpose_mul,hv,show F.transpose= -F from hF,Matrix.neg_mul,
        Matrix.mul_neg,Matrix.mul_assoc]
    have unit : w*r=1 := Treelabs.VolumeDensity.volume_unit n y
    have derivW (a : Index) : coordD a w=w*(Γ a).trace := Treelabs.VolumeDensity.density_derivative n y a
    have sumEq (j : Index) : (∑ a, (md a (w • U)) a j)=0 := by
      have e := dens j
      change (∑ a, coordD a (raisedDensity w v F a j))=0 at e
      simpa only [md,U,raisedDensity,hv] using e
    have eqn (j : Index) : w*(∑ a, (v*cov2 Γ F a*v) a j)=0 := by
      have each (a : Index) : md a (w • U) a j =
          w*((Γ a).trace*U a j+(v*cov2 Γ F a*v) a j-(Γ a*U) a j-(U*(Γ a).transpose) a j) := by
        rw [volume_product,derivW]
        have t := differentiate_raised g v Γ gi ig (metric_compatible g v hs gi) F a
        change md a U = _ at t
        simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,t,Matrix.sub_apply]; ring
      have eqsum := sumEq j
      simp only [each,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        cancel_trace Γ tor U j,cancel_skew Γ tor U hh j,sub_zero] at eqsum
      convert eqsum using 1; ring
    let L (j : Index) := divergence v Γ F j
    have lh : L ᵥ* v = 0 := by
      funext j
      have h := congrArg (fun x => r*x) (eqn j)
      rw [← mul_assoc,mul_comm r w,unit,one_mul,mul_zero,lower_div] at h
      exact h
    have allzero := congrArg (fun z : Index → A => z ᵥ* g) lh
    simp only [Matrix.vecMul_vecMul,ig,Matrix.vecMul_one,Matrix.zero_vecMul] at allzero
    exact fun j => congrFun allzero j
  · intro a b c
    have cancel : (∑ k, (Γ a k b*F k c+Γ a k c*F b k))+
        (∑ k, (Γ b k c*F k a+Γ b k a*F c k))+
        (∑ k, (Γ c k a*F k b+Γ c k b*F a k))=0 := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro k _
      rw [tor b a k,tor c a k,tor c b k,anti a k,anti b k,anti c k]; ring
    change cov2 Γ F a b c + cov2 Γ F b c a + cov2 Γ F c a b=0
    simp only [cov_entries]
    have h : coordD a (F b c)+coordD b (F c a)+coordD c (F a b)=0 := closed a b c
    linear_combination h - cancel
end Treelabs.MaxwellCovariant
