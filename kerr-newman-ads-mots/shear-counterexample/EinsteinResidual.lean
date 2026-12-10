import MaxwellStress

noncomputable section
namespace Treelabs.EinsteinResidual
open Treelabs.AnalyticGerms Treelabs.Curvature Treelabs.SeedGeometry Treelabs.SeedCharts
open Treelabs.SpatialEinstein Treelabs.MaxwellStress Treelabs.Directions Treelabs.EvolutionProgram
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
def field (n : Bool) (y : I → ℝ) :=
  let g := block (G n y)
  let v := block (V n y)
  ric v (loweredR g (connection g v)) - stress g v (form (state n y)) - scalar (-3) • g

def reversed (g v T : Tensor2) := T - (half*contract v T) • g

private theorem contract_sub (v M N : Tensor2) : contract v (M-N)=contract v M-contract v N := by
  simp [contract,Matrix.mul_sub]
private theorem contract_scale (v M : Tensor2) (w : A) : contract v (w • M)=w*contract v M := by
  simp [contract]
private theorem trace_metric (g v : Tensor2) (ig : v*g=1) : contract v g=4 := by
  simp [contract,ig]
private theorem half_one : half+half=1 := by change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num

theorem stress_trace (g v F : Tensor2) (ig : v*g=1) : contract v (stress g v F)=0 := by
  rw [stress,contract_sub,contract_scale,contract_scale,trace_metric g v ig]
  linear_combination -2*(contract v (gram v F))*half_one

private theorem cov_sub (Γ : Index → Tensor2) (M N : Tensor2) (e : Index) :
    cov2 Γ (M-N) e=cov2 Γ M e-cov2 Γ N e := by
  have hh : md e (M-N)=md e M-md e N := by apply Matrix.ext; intro i j; exact d_sub _ _ _
  simp only [cov2,hh,Matrix.mul_sub,Matrix.sub_mul]; abel
private theorem div_sub (Γ : Index → Tensor2) (v M N : Tensor2) (b : Index) :
    divergence v Γ (M-N) b=divergence v Γ M b-divergence v Γ N b := by
  simp only [divergence,cov_sub,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem div_scale_metric (g v : Tensor2) (Γ : Index → Tensor2) (ig : v*g=1)
    (met : ∀ e, md e g=(Γ e).transpose*g+g*Γ e) (w : A) (b : Index) :
    divergence v Γ (w • g) b=coordD b w := by
  have each (e : Index) : cov2 Γ (w • g) e=coordD e w • g := by
    have he : md e (w • g)=coordD e w • g+w • md e g := by
      apply Matrix.ext; intro a b; exact d_mul _ _ _
    simp only [cov2,he,met,smul_add,Matrix.mul_smul,Matrix.smul_mul]; abel
  have row (a : Index) : (∑ c, v a c*(coordD a w*g c b))=coordD a w*(v*g) a b := by
    simp only [Matrix.mul_apply,Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
  simp only [divergence,each,Matrix.smul_apply,smul_eq_mul,row,ig,Matrix.one_apply,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem seed_residual_divergence (n : Bool) (y : I → ℝ) (b : Index) :
    let g := block (G n y)
    let v := block (V n y)
    divergence v (connection g v) (reversed g v (field n y)) b=0 := by
  let g := block (G n y)
  let v := block (V n y)
  let Γ := connection g v
  let F := form (state n y)
  let R := ric v (loweredR g Γ)
  let S := stress g v F
  let Λ := scalar (-3)
  obtain ⟨hG,_,hI,_,hJ⟩ := metric_facts n y
  have gi : g*v=1 := block_inv _ _ hI
  have ig : v*g=1 := block_inv _ _ hJ
  have met := metric_compatible g v (block_sym _ hG) gi
  have hB : 2*divergence v Γ R b = coordD b (contract v R) := seed_bianchi n y b
  have hS : divergence v Γ S b=0 := seed_stress_conserved n y b
  have trS : contract v S=0 := stress_trace g v F ig
  have hΛ : coordD b Λ=0 := d_scalar _ _
  have h4 : coordD b 4=0 := d_scalar _ 4
  have hh : coordD b half=0 := d_scalar _ _
  change divergence v Γ (reversed g v (R-S-Λ • g)) b=0
  simp only [reversed,div_sub,div_scale_metric g v Γ ig met,hS,hΛ,contract_sub,contract_scale,trS,
    trace_metric g v ig,sub_zero]
  unfold coordD at *
  rw [d_mul,hh,zero_mul,zero_add,d_sub,d_mul,hΛ,h4,zero_mul,mul_zero,add_zero,sub_zero,← hB]
  linear_combination -(divergence v Γ R b)*half_one

theorem field_spatial (n : Bool) (y : I → ℝ) (i j : Axis) :
    field n y i.succ j.succ=0 := by
  have hv := block_sym _ (metric_facts n y).2.2.2.1
  simp only [field,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,seed_spatial_einstein n y,
    stress_eq _ _ _ hv]; ring

theorem field_symmetric (n : Bool) (y : I → ℝ) : (field n y).transpose=field n y := by
  obtain ⟨hG,_,hi,hV,_⟩ := metric_facts n y
  let g := block (G n y)
  let v := block (V n y)
  have gs : g.transpose=g := block_sym _ hG
  have vs : v.transpose=v := block_sym _ hV
  have gi : g*v=1 := block_inv _ _ hi
  have hr : (ric v (loweredR g (connection g v))).transpose=ric v (loweredR g (connection g v)) := by
    apply Matrix.ext; intro i j; exact ric_symmetric _ _ gs vs gi j i
  let F := form (state n y)
  let R := ric v (loweredR g (connection g v))
  have symP : (gram v F).transpose=gram v F := by
    simp only [gram,Matrix.transpose_mul,Matrix.transpose_transpose,vs,Matrix.mul_assoc]
  have symS : (stress g v F).transpose=stress g v F := by
    simp only [stress,Matrix.transpose_sub,Matrix.transpose_smul,symP,gs]
  change (R-stress g v F-scalar (-3) • g).transpose=R-stress g v F-scalar (-3) • g
  rw [Matrix.transpose_sub,Matrix.transpose_sub,show R.transpose=R from hr,symS,Matrix.transpose_smul,gs]

theorem seed_residual_shape (n : Bool) (y : I → ℝ) :
    let g := block (G n y)
    let v := block (V n y)
    let T := field n y
    let Z := reversed g v T
    Z.transpose=Z ∧ Z 0 0=half*T 0 0 ∧ (∀ i : Axis, Z 0 i.succ=T 0 i.succ) ∧
      ∀ i j : Axis, Z i.succ j.succ=Z 0 0*G n y i j := by
  let T := field n y
  let V := Treelabs.SeedGeometry.V n y
  let Q := G n y
  let Z := reversed (block Q) (block V) T
  have spatial (i j : Axis) : T i.succ j.succ=0 := field_spatial n y i j
  have splitSum (f : Index → A) : (∑ a, f a)=f 0+∑ i : Axis, f i.succ := Fin.sum_univ_succ f
  have tt (M : Spatial) : block M 0 0 = -1 := rfl
  have ti (M : Spatial) (i : Axis) : block M 0 i.succ = 0 := rfl
  have it (M : Spatial) (i : Axis) : block M i.succ 0 = 0 := rfl
  have tr : contract (block V) T= -(T 0 0) := by
    simp only [contract,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,splitSum,spatial,tt,ti,it,
      mul_zero,zero_mul,Finset.sum_const_zero,neg_one_mul,add_zero]
  have sym : Z.transpose=Z := by
    simp only [Z,reversed,Matrix.transpose_sub,Matrix.transpose_smul,show T.transpose=T from field_symmetric n y,
      block_sym Q (metric_facts n y).1]
  have time : Z 0 0=half*T 0 0 := by
    simp only [Z,reversed,tr,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,tt]
    linear_combination -(T 0 0)*half_one
  refine ⟨sym,time,fun i => ?_,fun i j => ?_⟩
  · change Z 0 i.succ=T 0 i.succ
    simp only [Z,reversed,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,ti,mul_zero,sub_zero]
  · change Z i.succ j.succ=Z 0 0*Q i j
    rw [time]
    simp only [Z,reversed,tr,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,spatial,
      show block Q i.succ j.succ=Q i j from rfl]; ring
end Treelabs.EinsteinResidual
