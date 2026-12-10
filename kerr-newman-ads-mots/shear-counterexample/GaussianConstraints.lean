import EinsteinPropagation

noncomputable section
namespace Treelabs.GaussianConstraints
open Treelabs.AnalyticGerms Treelabs.Curvature Treelabs.SeedGeometry Treelabs.SeedCharts
open Treelabs.SpatialEinstein Treelabs.MaxwellStress Treelabs.Directions Treelabs.EvolutionProgram
open Treelabs.GaussianRicci Treelabs.EinsteinResidual
open scoped Matrix BigOperators
set_option maxHeartbeats 2200000
abbrev intrinsic (Q V : Spatial) : Spatial := Matrix.of (spatialRic (spatialConn Q V))
private theorem tt (Q : Spatial) : block Q 0 0= -1 := rfl
private theorem ti (Q : Spatial) (a : Axis) : block Q 0 a.succ=0 := rfl
private theorem it (Q : Spatial) (a : Axis) : block Q a.succ 0=0 := rfl
private theorem ss (Q : Spatial) (a b : Axis) : block Q a.succ b.succ=Q a b := rfl
private theorem splitSum (f : Index → A) : (∑ a, f a)=f 0+∑ i : Axis, f i.succ := Fin.sum_univ_succ f
private theorem slice_trace (v : Spatial) (S : Tensor2) :
    contract (block v) S= -S 0 0+(v*Matrix.of (fun i j : Axis => S i.succ j.succ)).trace := by
  simp only [contract,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,splitSum,tt,ti,it,ss,Matrix.of_apply,
    zero_mul,Finset.sum_const_zero,zero_add,add_zero,neg_one_mul]

private theorem spatial_curvature (Γ : Index → Tensor2) (γ : Axis → Spatial) (K M : Spatial)
    (h : Components Γ γ K M) (i j : Axis) :
    (∑ a : Axis, riemann Γ a.succ j.succ a.succ i.succ)=spatialRic γ i j+
      M.trace*K j i - (M.transpose*K) j i := by
  have row (a : Axis) : riemann Γ a.succ j.succ a.succ i.succ =
      (d (sp a) (γ j a i) - d (sp j) (γ a a i) + (∑ k, γ a a k*γ j k i) -
        (∑ k, γ j a k*γ a k i)) + (M a a*K j i - M a j*K a i) := by
    change coordD a.succ (Γ j.succ a.succ i.succ) - coordD j.succ (Γ a.succ a.succ i.succ) +
      ((∑ k, Γ a.succ a.succ k*Γ j.succ k i.succ)-(∑ k, Γ j.succ a.succ k*Γ a.succ k i.succ))=_
    simp only [splitSum,h.ijk,h.itj,h.ijt,coordD,coordinate,Fin.cases_succ]; ring
  simp only [row,Finset.sum_add_distrib,Finset.sum_sub_distrib,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,spatialRic]; ring

/-- Twice the geometric normal Einstein component, before subtracting the
Maxwell energy and cosmological term, contains spatial derivatives only. -/
theorem seed_gauss (n : Bool) (y : I → ℝ) :
    let Q := G n y
    let W := V n y
    let M := W*K n y
    let g := block Q
    let v := block W
    let Ric := ric v (loweredR g (connection g v))
    2*Ric 0 0 + contract v Ric=(W*intrinsic Q W).trace+M.trace^2-(M*M).trace := by
  let Q := G n y
  let W := V n y
  let B := K n y
  let M := W*B
  let g := block Q
  let v := block W
  let Γ := connection g v
  let R := loweredR g Γ
  let Ric := ric v R
  let S : Spatial := Matrix.of (fun i j : Axis => Ric i.succ j.succ)
  let L : Spatial := Matrix.of (fun i j : Axis => R 0 i.succ 0 j.succ)
  let γ := spatialConn Q W
  obtain ⟨hg,hk,hi,hv,ig⟩ := metric_facts n y
  obtain ⟨al,af,_,_⟩ := lower_symmetries g v (block_sym _ hg) (block_inv _ _ hi)
  have a0 (a b : Axis) : R a.succ 0 b.succ 0=R 0 a.succ 0 b.succ := by
    change loweredR g Γ _ _ _ _=_
    rw [af,al 0 a.succ b.succ 0,neg_neg]
  have r00 : Ric 0 0=(W*L.transpose).trace := by
    change (∑ u, ∑ a, (block W) u a*R u 0 a 0)=_
    have repeated : R 0 0 0 0=0 := by
      change (g*riemann Γ 0 0) 0 0=0
      simp [riemann,bracket]
    simp only [splitSum,tt,ti,it,ss,zero_mul,repeated,mul_zero,Finset.sum_const_zero,zero_add,add_zero,a0]
    rfl
  have r0 (i j : Axis) : riemann Γ 0 j.succ 0 i.succ = -L i j := by
    change _ = -((block Q)*riemann Γ 0 j.succ) 0 i.succ
    simp only [Matrix.mul_apply,splitSum,tt,ti,zero_mul,Finset.sum_const_zero,add_zero,neg_one_mul,neg_neg]
  have symM : M.transpose*B = B*M := by
    simp only [M,Matrix.transpose_mul,show B.transpose=B from hk,show W.transpose=W from hv,Matrix.mul_assoc]
  have s : S= -(L)+intrinsic Q W + M.trace • B-B*M := by
    apply Matrix.ext; intro i j
    have h := ric_connection g v (block_sym _ hv) (block_inv _ _ ig) Γ i.succ j.succ
    rw [Fin.sum_univ_succ,r0,spatial_curvature Γ γ B M
      (connection_components Q W B (fun a b => (derivatives n y 0 a b).2)),symM] at h
    have symB : B j i=B i j := congrArg (fun m : Spatial => m i j) hk
    have symBM : (B*M) j i=(B*M) i j := by
      have hh : (B*M).transpose=B*M := by rw [Matrix.transpose_mul,show B.transpose=B from hk,symM]
      exact congrArg (fun m : Spatial => m i j) hh
    change Ric i.succ j.succ = -L i j+spatialRic γ i j+M.trace*B i j-(B*M) i j
    rw [symB,symBM] at h
    exact h.trans (by ring)
  have lt : (W*L.transpose).trace=(W*L).trace := by
    rw [← Matrix.trace_transpose (W*L.transpose),Matrix.transpose_mul,Matrix.transpose_transpose,
      show W.transpose=W from hv,Matrix.trace_mul_comm]
  change 2*Ric 0 0+contract (block W) Ric=_
  rw [slice_trace]
  change 2*Ric 0 0+(-Ric 0 0+(W*S).trace)=_
  rw [r00,lt,s,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_add,Matrix.mul_neg,Matrix.mul_smul,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_add,Matrix.trace_neg,Matrix.trace_smul,
    ← Matrix.mul_assoc W B M]
  change 2*_+(-_+(-_+_+M.trace*M.trace-(M*M).trace))=_
  ring

def momentum (γ : Axis → Spatial) (M : Spatial) (j : Axis) :=
  ∑ a, (d (sp a) (M a j)-d (sp j) (M a a)+(∑ k, γ a a k*M k j)-(∑ k, γ j a k*M k a))

/-- The four initial values required by seed_einstein_iff_initial are the
Hamiltonian and momentum defects for the actual metric, K and Maxwell field. -/
theorem seed_constraint_projections (n : Bool) (y : I → ℝ) :
    let Q := G n y
    let W := V n y
    let M := W*K n y
    let S := stress (block Q) (block W) (form (state n y))
    2*constraint n y 0=(W*intrinsic Q W).trace+M.trace^2-(M*M).trace-
      2*scalar (-3)-2*S 0 0 ∧
    ∀ j : Axis, constraint n y j.succ=momentum (spatialConn Q W) M j-S 0 j.succ := by
  let Q := G n y
  let W := V n y
  let B := K n y
  let M := W*B
  let g := block Q
  let v := block W
  let Γ := connection g v
  let Ric := ric v (loweredR g Γ)
  let S := stress g v (form (state n y))
  let Λ := scalar (-3)
  obtain ⟨_,_,_,hv,ig⟩ := metric_facts n y
  have iginv : v*g=1 := block_inv _ _ ig
  have tr : contract v (Ric-S-Λ • g)=contract v Ric-Λ*4 := by
    have trS : contract v S=0 := stress_trace g v _ iginv
    unfold contract at *
    simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,trS,sub_zero,iginv,
      Matrix.trace_one,smul_eq_mul]; norm_num
  have hh : half+half=1 := by change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
  constructor
  · have hz := seed_gauss n y
    change 2*(Ric 0 0-S 0 0-Λ*(-1)-(half*contract v (Ric-S-Λ • g))*(-1))=_
    rw [tr]
    change 2*Ric 0 0+contract v Ric=(W*intrinsic Q W).trace+M.trace^2-(M*M).trace at hz
    change _=(W*intrinsic Q W).trace+M.trace^2-(M*M).trace-2*Λ-2*S 0 0
    linear_combination hz + (contract v Ric-4*Λ)*hh
  · intro j
    have h := (gaussian_normal_ricci Γ (spatialConn Q W) B M
      (connection_components Q W B (fun a b => (derivatives n y 0 a b).2)) j).2
    have hm : Ric 0 j.succ=momentum (spatialConn Q W) M j :=
      (ric_connection g v (block_sym _ hv) iginv Γ 0 j.succ).trans h
    change Ric 0 j.succ-S 0 j.succ-Λ*0-(half*contract v (Ric-S-Λ • g))*0=_
    rw [hm,mul_zero,mul_zero,sub_zero,sub_zero]
end Treelabs.GaussianConstraints
