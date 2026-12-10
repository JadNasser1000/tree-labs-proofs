import CollarBackground
import RadialMomentum

noncomputable section
namespace Treelabs.CollarTerms
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedGeometry Treelabs.SeedCharts
open Treelabs.RadialGauss Treelabs.GaussianRicci Treelabs.GaussianConstraints Treelabs.InitialConstraints
open Treelabs.CollarFields Treelabs.CollarBackground Treelabs.CollarProgram Treelabs.SeedTime
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

abbrev Q (n : Bool) (y : I → ℝ) := cut (InitialConstraints.metric (data n y))
abbrev W (n : Bool) (y : I → ℝ) := cut (InitialConstraints.inverse (data n y))
abbrev T0 (n : Bool) (y : I → ℝ) : Leaf := Matrix.of (bg n y).tangential
abbrev T (n : Bool) (y : I → ℝ) := cut (second (data n y))
abbrev w (n : Bool) (y : I → ℝ) := fun a => U n y (.w a)
abbrev M (n : Bool) (y : I → ℝ) := W n y*shape (Q n y)
abbrev L (n : Bool) (y : I → ℝ) := W n y*T n y
abbrev Gm (n : Bool) (y : I → ℝ) := leafConn (Q n y) (W n y)
abbrev O := operation
theorem hal (n : Bool) (y : I → ℝ) : System.half (O n y)=Curvature.half := by
  change number (1/2)=Curvature.half; rw [number_eq]; simp [Curvature.half]
theorem identity (n : Bool) (y : I → ℝ) (a b : I) : System.delta (O n y) a b=(1:Leaf) a b := by
  change number (if a=b then 1 else 0)=_; split_ifs with h
  · subst b; rw [number_eq,Matrix.one_apply_eq]; rfl
  · rw [number_eq,Matrix.one_apply_ne h]; rfl
theorem raised (n : Bool) (y : I → ℝ) (i j : I) :
    System.raised (O n y) (bg n y) i j=W n y i j :=
  (congrArg (fun S : Leaf => S i j) (metric_split n y).2).symm
theorem physical_conn (n : Bool) (y : I → ℝ) (k a b : I) :
    System.gamma (O n y) (bg n y) k a b=Gm n y a k b := by
  obtain ⟨_,_,_,ig⟩ := base_facts n y
  obtain ⟨rz,dz,_⟩ := gauge n y
  have h := ConformalLeaf.scaled_connection (CollarBackground.g n y) (CollarBackground.v n y)
    (U n y .z) (U n y .v) (fun j => U n y (.p j)) rz ig dz
  rw [← (metric_split n y).1,← (metric_split n y).2,← background_connection] at h
  change _ = leafConn (Q n y) (W n y) a k b
  rw [h]
  simp only [System.gamma,identity,Matrix.one_apply,ite_mul,one_mul,zero_mul,ConformalLeaf.aug,
    ConformalLeaf.up,Matrix.mulVec,dotProduct,Fin.sum_univ_two,System.sum2,Matrix.of_apply]; rfl
theorem physical_curvature (n : Bool) (y : I → ℝ) :
    (W n y*leafRic (Gm n y)).trace=U n y .v*((bg n y).scalar-
      2*System.lapHat (O n y) (bg n y)) := by
  obtain ⟨gs,vs,gi,ig⟩ := base_facts n y
  obtain ⟨rz,dz,_⟩ := gauge n y
  have h := ConformalLeaf.scaled_curvature _ _ _ _ _ gi ig gs vs rz dz
  rw [← (metric_split n y).1,← (metric_split n y).2,← background_connection] at h
  rw [base_curvature]
  change _=U n y .v*(_-2*_)
  rw [h]
  simp only [System.lapHat,System.sum2,ConformalLeaf.lap,Fin.sum_univ_two]; rfl
theorem mixed_shape (n : Bool) (y : I → ℝ) :
    Matrix.of (System.mixedA (O n y) (bg n y))=M n y := by
  let z := U n y .z
  let r := U n y .v
  let h := U n y .h
  let G := CollarBackground.g n y
  let V := CollarBackground.v n y
  have dot (i j : I) : dr (z*G i j)=h*z*G i j+z*dr (G i j) := by
    exact (d_mul (sp 0) z (G i j)).trans (by rw [show d (sp 0) z=h*z from (gauge n y).2.2])
  have dmat : shape (z • G)=(Curvature.half*(h*z)) • G+z • shape G := by
    apply Matrix.ext; intro i j
    change Curvature.half*dr (z*G i j)=Curvature.half*(h*z)*G i j+z*(Curvature.half*dr (G i j))
    rw [dot]; ring
  have rz : r*z=1 := (gauge n y).1
  have r1 : r*(Curvature.half*(h*z))=Curvature.half*h := by linear_combination (Curvature.half*h)*rz
  have mat : M n y=(Curvature.half*h) • (1:Leaf)+vel n y := by
    change W n y*shape (Q n y)=_
    rw [show Q n y=z • G from (metric_split n y).1,show W n y=r • V from (metric_split n y).2]
    rw [dmat,Matrix.smul_mul,Matrix.mul_add,smul_add,Matrix.mul_smul,Matrix.mul_smul,smul_smul,smul_smul,
      r1,rz,one_smul,show V*G=1 from (base_facts n y).2.2.2,← show vel n y=V*shape G from background_velocity n y]
  rw [mat]; apply Matrix.ext; intro i j
  simp only [Matrix.of_apply,System.mixedA,hal,identity,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; rfl
theorem tangent_form (n : Bool) (y : I → ℝ) :
    T n y=T0 n y+(Curvature.half*(U n y .tau-(W n y*T0 n y).trace)) • Q n y := by
  obtain ⟨_,_,_,_,_,hT⟩ := coeff_values n y
  apply Matrix.ext; intro i j
  simp only [T0,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,← hT]
  apply Subtype.ext; apply Filter.Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall; intro p
  let x := p.2
  let F := prescribed n y
  let V := inv2 n y x
  let S := fun a b => F.tangential a b (cylinderMap x)
  let tr := V 0 0*S 0 0+V 0 1*S 1 0+(V 1 0*S 0 1+V 1 1*S 1 1)
  change S i j+(slice n y .tau x-tr)/2*metric2 n y x i j=
    S i j+((1/2:ℂ)*(slice n y .tau x-tr))*metric2 n y x i j
  ring
theorem mixed_second (n : Bool) (y : I → ℝ) :
    Matrix.of (System.mixedT (O n y) (bg n y))=L n y := by
  have gi : W n y*Q n y=1 := (cut_facts n y).2.2.2
  change _=W n y*T n y
  rw [tangent_form,Matrix.mul_add,Matrix.mul_smul,gi]
  apply Matrix.ext; intro i j
  simp only [Matrix.of_apply,System.mixedT,System.baseT,System.sum2,hal,identity,raised,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.trace,Matrix.diag_apply,
    Fin.sum_univ_two]; rfl
theorem full_mix (n : Bool) (y : I → ℝ) :
    mix (data n y)=RadialMomentum.blockK (w n y) (W n y *ᵥ w n y) (L n y) := by
  have sk : second (data n y)=RadialMomentum.blockK (w n y) (w n y) (T n y) := by
    apply Matrix.ext; intro i j; refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  change InitialConstraints.inverse (data n y)*second (data n y)=_
  rw [(init_blocks n y).2,sk,RadialMomentum.components]
theorem traces (n : Bool) (y : I → ℝ) :
    (M n y).trace=U n y .h ∧ (L n y).trace=U n y .tau := by
  have rv : (W n y*shape (Q n y)).trace=
      Curvature.half*(InitialConstraints.inverse (data n y)*VolumeDensity.derivativeMatrix (sp 0)
        (InitialConstraints.metric (data n y))).trace := by
    have sr (f : EvolutionProgram.Axis → A) : (∑ k, f k)=f 0+∑ i : I, f i.succ := Fin.sum_univ_succ f
    have dex (q v : Leaf) : (extend v*VolumeDensity.derivativeMatrix (sp 0) (extend q)).trace=(v*radial q).trace := by
      have rr (v : Leaf) : extend v 0 0=1 := rfl
      have ti (v : Leaf) (i : I) : extend v 0 i.succ=0 := rfl
      have it (v : Leaf) (i : I) : extend v i.succ 0=0 := rfl
      have ij (v : Leaf) (i j : I) : extend v i.succ j.succ=v i j := rfl
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,sr,rr,ti,it,ij,VolumeDensity.derivativeMatrix,
        radial,Matrix.of_apply,show d (sp 0) 1=0 from d_scalar _ 1,d_zero,zero_mul,mul_zero,zero_add,add_zero,Finset.sum_const_zero]
    conv_rhs => rw [(init_blocks n y).1,(init_blocks n y).2,dex]
    simp only [shape,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  constructor
  · exact rv.trans (initial_radial_mean n y)
  · have h := initial_trace_second n y
    rw [full_mix,RadialMomentum.mixed_trace] at h; exact h
end Treelabs.CollarTerms
