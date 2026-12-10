import ConformalLeaf
noncomputable section
namespace Treelabs.RadialMomentum
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedGeometry Treelabs.SeedCharts
open Treelabs.RadialGauss Treelabs.GaussianRicci Treelabs.GaussianConstraints Treelabs.EvolutionProgram
open Treelabs.ConformalLeaf
open scoped Matrix BigOperators
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
def blockK (a b : I → A) (T : Leaf) : Spatial :=
  Matrix.of (Fin.cases (Fin.cases 0 a) (fun i => Fin.cases (b i) (T i)))
def divMixed (γ : I → Leaf) (T : Leaf) (j : I) :=
  ∑ a, (D a (T a j)+∑ k, (γ a a k*T k j-γ a k j*T a k))
private theorem s3 (f : Axis → A) : (∑ k, f k)=f 0+∑ i : I, f i.succ := Fin.sum_univ_succ f
private theorem tt (a b : I → A) (t : Leaf) : blockK a b t 0 0=0 := rfl
private theorem ti (a b : I → A) (t : Leaf) (j : I) : blockK a b t 0 j.succ=a j := rfl
private theorem it (a b : I → A) (t : Leaf) (j : I) : blockK a b t j.succ 0=b j := rfl
private theorem ij (a b : I → A) (t : Leaf) (j k : I) : blockK a b t j.succ k.succ=t j k := rfl
theorem mixed_square (w W : I → A) (T : Leaf) :
    (blockK w W T*blockK w W T).trace=2*(∑ i,w i*W i)+(T*T).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,s3,tt,ti,it,ij,zero_mul,zero_add,Finset.sum_add_distrib,Fin.sum_univ_two,d_add]; ring
theorem mixed_trace (w W : I → A) (T : Leaf) : (blockK w W T).trace=T.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,s3,tt,ij,zero_add]

theorem components (v T : Leaf) (w : I → A) :
    extend v*blockK w w T=blockK w (v *ᵥ w) (v*T) := by
  have rr : extend v 0 0=1 := rfl
  have ra (a : I) : extend v 0 a.succ=0 := rfl
  have ar (a : I) : extend v a.succ 0=0 := rfl
  have aa (a b : I) : extend v a.succ b.succ=v a b := rfl
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  all_goals simp only [Matrix.mul_apply,s3,rr,ra,ar,aa,tt,ti,it,ij,Matrix.mulVec,dotProduct,
    zero_mul,one_mul,mul_zero,Finset.sum_const_zero,zero_add,add_zero]

theorem normal (q v T : Leaf) (w : I → A) :
    let γ := leafConn q v
    let M := v*shape q
    momentum (spatialConn (extend q) (extend v)) (blockK w (v *ᵥ w) T) 0 =
      divVec γ (v *ᵥ w)-d (sp 0) T.trace-(M*T).trace := by
  have h := radial_connection q v
  dsimp only
  simp only [momentum,s3,h.rrr,h.rar,h.rra,h.arr,h.raa,h.aar,h.ara,h.aaa,tt,ti,it,ij,
    divVec,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,D,d_sum,d_zero,mul_zero,zero_mul,
    Finset.sum_const_zero,zero_add,add_zero,sub_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Fin.sum_univ_two,d_add]; ring

theorem tangent (q v T : Leaf) (w : I → A) (j : I) (gs : q.transpose=q) (vs : v.transpose=v) :
    let γ := leafConn q v
    let M := v*shape q
    momentum (spatialConn (extend q) (extend v)) (blockK w (v *ᵥ w) T) j.succ =
      d (sp 0) (w j)+divMixed γ T j+M.trace*w j-D j T.trace := by
  have h := radial_connection q v
  have tor := torsion q v gs
  have sym (a : I) : shape q j a=shape q a j := by
    change _*d _ (q j a)=_*d _ (q a j); rw [show q j a=q a j from congrArg (fun m : Leaf => m a j) gs]
  have vs' : v 1 0=v 0 1 := congrArg (fun m : Leaf => m 0 1) vs
  dsimp only
  simp only [momentum,s3,h.rrr,h.rar,h.rra,h.arr,h.raa,h.aar,h.ara,h.aaa,tt,ti,it,ij,
    divMixed,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,D,d_sum,d_zero,
    mul_zero,zero_mul,neg_mul,Finset.sum_const_zero,zero_add,add_zero,sub_zero,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Fin.sum_univ_two,vs',sym 0,sym 1,tor j 0 0,tor j 1 0,tor j 0 1,tor j 1 1,d_add]
  ring
end Treelabs.RadialMomentum
