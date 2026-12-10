import CollarAgreement
import TimeForms
import FluxTransition
noncomputable section
namespace Treelabs.TimeCandidate
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedCharts Treelabs.CollarFields
open Treelabs.InversionGerm Treelabs.GermPullback Treelabs.GermConstraints
open Treelabs.TransitionDerivative Treelabs.BackgroundOverlap Treelabs.RadialGauss
open Treelabs.EvolutionProgram Treelabs.SeedGeometry Treelabs.SpatialNaturality Treelabs.InitialRestriction
open Treelabs.SeedTime Filter
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

/-! ### Block extension of the angular Jacobian to the three spatial coordinates -/
theorem e00 (q : Leaf) : extend q 0 0=1 := rfl
theorem e0s (q : Leaf) (a : I) : extend q 0 a.succ=0 := rfl
theorem es0 (q : Leaf) (a : I) : extend q a.succ 0=0 := rfl
theorem ess (q : Leaf) (a b : I) : extend q a.succ b.succ=q a b := rfl
theorem split3 (f : Axis → A) : (∑ k, f k)=f 0+∑ i : I, f i.succ := Fin.sum_univ_succ f
theorem extend_mul (a b : Leaf) : extend a*extend b=extend (a*b) := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [Matrix.mul_apply,split3,e00,e0s,es0,ess,mul_one,mul_zero,zero_mul,one_mul,
      Finset.sum_const_zero,add_zero,zero_add]
theorem extend_one : extend (1:Leaf)=1 := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · exact (Matrix.one_apply_ne (Fin.succ_ne_zero j).symm).symm
  · exact (Matrix.one_apply_ne (Fin.succ_ne_zero i)).symm
  · rw [ess,Matrix.one_apply,Matrix.one_apply]; simp only [Fin.succ_inj]
theorem extend_transpose (a : Leaf) : (extend a).transpose=extend a.transpose := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl
theorem extend_map (f : A →+* A) (a : Leaf) : (extend a).map f=extend (a.map f) := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact map_one f
  · exact map_zero f
  · exact map_zero f
  · rfl

/-! ### Time independence of the transition data -/
theorem dt_lift (f : X → ℂ) (hf : AnalyticAt ℂ f 0) : d dt (lift f hf)=0 := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [(continuous_snd.continuousAt (x := (0:Event))).tendsto hf.eventually_analyticAt] with p hp
  have e := (hp.differentiableAt.hasFDerivAt.comp p (ContinuousLinearMap.snd ℂ ℂ X).hasFDerivAt).fderiv
  change fderiv ℂ (f ∘ Prod.snd) p dt=0
  rw [e]; change fderiv ℂ f p.2 (0:X)=0; exact map_zero _
def Dt (M : Matrix m k A) : Matrix m k A := Matrix.of fun i j => d dt (M i j)
theorem Dt_mul {l m k : Type} [Fintype m] (M : Matrix l m A) (N : Matrix m k A) : Dt (M*N)=Dt M*N+M*Dt N := by
  apply Matrix.ext; intro i j
  simp only [Dt,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,d_sum,d_mul,Finset.sum_add_distrib]
theorem Dt_transpose {m k : Type} (M : Matrix m k A) : Dt M.transpose=(Dt M).transpose := rfl
theorem Dt_one {m : Type} [DecidableEq m] : Dt (1:Matrix m m A)=0 := by
  apply Matrix.ext; intro i j
  by_cases h : i=j
  · subst h; simp only [Dt,Matrix.of_apply,Matrix.one_apply_eq,Matrix.zero_apply]; exact d_scalar _ 1
  · simp only [Dt,Matrix.of_apply,Matrix.one_apply_ne h,Matrix.zero_apply]; exact d_zero _
theorem Dt_inverse {m : Type} [Fintype m] [DecidableEq m] (M N : Matrix m m A) (hM : Dt M=0) (h : N*M=1) :
    Dt N=0 := by
  have e := congrArg Dt h
  rw [Dt_mul,hM,Matrix.mul_zero,add_zero,Dt_one] at e
  have r : M*N=1 := mul_eq_one_comm.mp h
  calc Dt N=Dt N*(M*N) := by rw [r,Matrix.mul_one]
       _=0 := by rw [← Matrix.mul_assoc,e,Matrix.zero_mul]
theorem Dt_extend (a : Leaf) : Dt (extend a)=Matrix.of (Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (Dt a i))) := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact d_scalar _ 1
  · exact d_zero _
  · exact d_zero _
  · rfl

section
variable (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0)
local notation "φ" => (SeedTransition.m y hu)
local notation "Jc" => (J y hu)
local notation "Kc" => (SeedTransition.back y hu n)
theorem dt_J : Dt Jc=0 := by
  apply Matrix.ext; intro a b
  change d dt (lift _ (jac_an y hu a b))=0; exact dt_lift _ _
theorem dt_K : Dt Kc=0 := Dt_inverse Jc Kc (dt_J y hu) (SeedTransition.inverse_j y hu n).1
/-- The spatial Jacobian of the transition and its inverse. -/
def H : Spatial := extend Jc
def P : Spatial := extend Kc
theorem dt_H : Dt (H y hu)=0 := by
  rw [H,Dt_extend,dt_J]; apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl
theorem dt_P : Dt (P n y hu)=0 := by
  rw [P,Dt_extend,dt_K]; apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl
theorem PH : P n y hu*H y hu=1 := by rw [P,H,extend_mul,(SeedTransition.inverse_j y hu n).1,extend_one]
theorem HP : H y hu*P n y hu=1 := by rw [P,H,extend_mul,(SeedTransition.inverse_j y hu n).2,extend_one]
theorem change : Change φ (H y hu) (P n y hu) where
  chain a x := by
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [split3]; simp only [H,e00,es0,one_mul,zero_mul,Finset.sum_const_zero,add_zero]
      exact (transverse y hu x).2
    · rw [split3]; simp only [H,e0s,ess,zero_mul,zero_add]
      exact angular_chain y hu x i
  mixed a b c := by
    refine Fin.cases ?_ (fun k => ?_) c
    · have z (a b : Axis) : d (sp a) (H y hu 0 b)=0 := by
        refine Fin.cases ?_ (fun j => ?_) b
        · exact d_scalar _ 1
        · exact d_zero _
      rw [z,z]
    · refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · rfl
      · exact (jac_radial y hu k j).trans (d_zero _).symm
      · exact (d_zero _).trans (jac_radial y hu k i).symm
      · exact jac_mixed y hu k i j
  left := PH n y hu
  right := HP n y hu
theorem dt_pull (x : A) : d dt (φ x)=φ (d dt x) := (transverse y hu x).1
end
end Treelabs.TimeCandidate
