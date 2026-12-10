import LeafCurvatureTransition
import CollarOverlap
noncomputable section
namespace Treelabs.SeedTransition
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.SeedCharts Treelabs.RadialGauss Treelabs.CollarFields
open Treelabs.Curvature Treelabs.InversionGerm Treelabs.BackgroundOverlap Treelabs.TransitionDerivative
open Treelabs.LeafNaturality Treelabs.LeafCurvatureTransition Treelabs.CollarBackground
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
variable (y : I → ℝ) (hu : t (embed y)≠0)
abbrev m := (transition y hu).pull
def matrixMap : Leaf →+* Leaf := (m y hu).mapMatrix
theorem mm (a : Leaf) : matrixMap y hu a=a.map (m y hu) := rfl
abbrev j := J y hu
def back (n : Bool) := v n y*((j y hu).transpose*matrixMap y hu (g (!n) (opposite y)))
theorem inverse_j (n : Bool) : back y hu n*j y hu=1 ∧ j y hu*back y hu n=1 := by
  have e : back y hu n*j y hu=1 := by
    unfold back; rw [Matrix.mul_assoc]
    rw [← show g n y=(j y hu).transpose*matrixMap y hu (g (!n) (opposite y))*j y hu from
      (prescribed_tensor_germs n y hu).1.symm]
    exact (base_facts n y).2.2.2
  exact ⟨e,mul_eq_one_comm.mp e⟩
theorem inverse_metric (n : Bool) :
    j y hu*v n y*(j y hu).transpose=matrixMap y hu (v (!n) (opposite y)) := by
  let G := matrixMap y hu (g (!n) (opposite y))
  let V := matrixMap y hu (v (!n) (opposite y))
  let H := j y hu
  let W := H*v n y*H.transpose
  have gv : G*V=1 := (map_mul (matrixMap y hu) _ _).symm.trans
    ((congrArg (matrixMap y hu) (base_facts (!n) (opposite y)).2.2.1).trans (map_one _))
  have prod : W*G=1 := by
    change H*v n y*H.transpose*G=1
    rw [Matrix.mul_assoc,Matrix.mul_assoc]; exact (inverse_j y hu n).2
  change W=V
  calc W=W*(G*V) := by rw [gv,Matrix.mul_one]
       _=V := by rw [← Matrix.mul_assoc,prod,Matrix.one_mul]
theorem raised_covariant (n : Bool) :
    j y hu*v n y=matrixMap y hu (v (!n) (opposite y))*(back y hu n).transpose := by
  have jp := (inverse_j y hu n).1
  have e := congrArg (fun a : Leaf => a*(back y hu n).transpose) (inverse_metric y hu n)
  rw [Matrix.mul_assoc,← Matrix.transpose_mul,jp,Matrix.transpose_one,Matrix.mul_one] at e
  exact e
theorem gamma_transition (n : Bool) (i : I) :
    j y hu*gamma n y i=weighted (j y hu) i (fun a => matrixMap y hu (gamma (!n) (opposite y) a))*j y hu+
      D i (j y hu) := by
  simp only [background_connection]
  exact connection_transition y hu _ _ _ _ (prescribed_tensor_germs n y hu).1.symm
    (base_facts ..).1 (base_facts ..).1 (base_facts ..).2.2.1 (base_facts ..).2.2.2 i
theorem scalar_transition (n : Bool) :
    (bg n y).scalar=m y hu (bg (!n) (opposite y)).scalar := by
  rw [base_curvature,base_curvature,background_connection,background_connection]
  let R := leafRic (leafConn (g (!n) (opposite y)) (v (!n) (opposite y)))
  have ric := ricci_transition y hu _ _ _ _ (prescribed_tensor_germs n y hu).1.symm
    (base_facts (!n) (opposite y)).1 (base_facts n y).1 (base_facts (!n) (opposite y)).2.2.1 (base_facts n y).2.2.2
  rw [ric]; change (v n y*((j y hu).transpose*matrixMap y hu R*j y hu)).trace=_
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,inverse_metric,← map_mul]
  change (matrixMap y hu (v (!n) (opposite y)*R)).trace=_
  simp only [mm,Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]; rfl
private theorem rad_mul (a b : Leaf) : radial (a*b)=radial a*b+a*radial b := by
  apply Matrix.ext; intro i j
  simp only [radial,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,d_sum,d_mul,Finset.sum_add_distrib]
private theorem rad_map (a : Leaf) : radial (matrixMap y hu a)=matrixMap y hu (radial a) := by
  apply Matrix.ext; intro k l; exact (transverse y hu (a k l)).2
theorem second_metric (n : Bool) :
    shape (g n y)=pull y hu (shape (g (!n) (opposite y))) := by
  let H := j y hu
  let G := g (!n) (opposite y)
  have hj : radial H=0 := by apply Matrix.ext; intro a b; exact jac_radial y hu a b
  have ht : radial H.transpose=0 := congrArg Matrix.transpose hj
  have hq : g n y=H.transpose*matrixMap y hu G*H := (prescribed_tensor_germs n y hu).1.symm
  rw [hq]; change half • radial (H.transpose*matrixMap y hu G*H)=H.transpose*matrixMap y hu (half • radial G)*H
  rw [rad_mul,rad_mul,hj,ht,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,rad_map]
  have mapped : matrixMap y hu (half • radial G)=half • matrixMap y hu (radial G) := by
    apply Matrix.ext; intro k l
    exact map_mul (m y hu) half (radial G k l)
  rw [mapped,Matrix.mul_smul,Matrix.smul_mul]
theorem velocity_transition (n : Bool) :
    j y hu*vel n y=matrixMap y hu (vel (!n) (opposite y))*j y hu := by
  rw [background_velocity,background_velocity,second_metric,map_mul]
  change j y hu*(v n y*((j y hu).transpose*matrixMap y hu (shape (g (!n) (opposite y)))*j y hu))=_
  simp only [← Matrix.mul_assoc,inverse_metric]
end Treelabs.SeedTransition
