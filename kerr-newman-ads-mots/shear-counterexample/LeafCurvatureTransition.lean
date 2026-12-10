import LeafNaturality
noncomputable section
namespace Treelabs.LeafCurvatureTransition
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.SeedCharts Treelabs.RadialGauss Treelabs.CollarFields
open Treelabs.Curvature Treelabs.GermPullback Treelabs.InversionGerm Treelabs.BackgroundOverlap Treelabs.TransitionDerivative
open Treelabs.LeafNaturality
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
def curvature (C : I → Leaf) := D 0 (C 1)-D 1 (C 0)+C 0*C 1-C 1*C 0
def contraction (F : Leaf) : Leaf := Matrix.of fun i j => if j=0 then -F 1 i else F 0 i
theorem contract_leaf (C : I → Leaf) : leafRic C=contraction (curvature C) := by
  apply Matrix.ext; intro i j
  have h : j=0 ∨ j=1 := by fin_cases j <;> simp
  rcases h with rfl|rfl <;> simp [leafRic,contraction,curvature,D,ConformalLeaf.jac,ConformalLeaf.D,Fin.sum_univ_two,Matrix.mul_apply]
  ring
theorem dM_add (a : I) (p q : Leaf) : D a (p+q)=D a p+D a q := by
  apply Matrix.ext; intro k b; exact d_add _ _ _
theorem dM_smul (a : I) (c : A) (p : Leaf) : D a (c • p)=da a c • p+c • D a p := by
  apply Matrix.ext; intro k b; exact d_mul _ _ _
private theorem mixed (p : Leaf) : D 0 (D 1 p)=D 1 (D 0 p) := by
  apply Matrix.ext; intro a b; exact commute _ _ _
private theorem gauge (j : Leaf) (C B : I → Leaf) (h : ∀ a, j*C a=B a*j+D a j) :
    j*curvature C=curvature B*j := by
  have dj (a b : I) : j*D a (C b)=D a (B b)*j+B b*D a j+D a (D b j)-D a j*C b := by
    have e := congrArg (D a) (h b)
    rw [dMatrix_mul,dM_add,dMatrix_mul] at e; rw [← e]; abel
  have cross (a b : I) : (B a*j)*C b=(B a*B b)*j+B a*D b j := by
    rw [Matrix.mul_assoc,h,Matrix.mul_add,Matrix.mul_assoc]
  simp only [curvature,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,← Matrix.mul_assoc,
    dj,h 0,h 1,Matrix.add_mul,cross,mixed]; abel
private theorem weighted_curvature (y : I → ℝ) (hu : t (embed y)≠0) (C : I → Leaf) :
    let j := J y hu
    let m := (transition y hu).pull
    let B := fun i => weighted j i (fun a => (C a).map m)
    curvature B=j.det • (curvature C).map m := by
  let j := J y hu
  let m := (transition y hu).pull
  let c := fun a => (C a).map m
  let dc := fun i a => (D i (C a)).map m
  have deriv (a b : I) : D a (c b)=j 0 a • dc 0 b+j 1 a • dc 1 b := by
    exact (dMatrix_pull y hu (C b) a).trans (Fin.sum_univ_two _)
  change curvature (fun a => weighted j a c)=j.det • (curvature C).map m
  have mapC : (curvature C).map m=dc 0 1-dc 1 0+c 0*c 1-c 1*c 0 := by
    apply Matrix.ext; intro a b
    simp only [curvature,dc,c,Matrix.map_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,map_sub,map_add,map_sum,map_mul]
  rw [mapC]; simp only [curvature,weighted,Fin.sum_univ_two,dM_add,dM_smul,deriv,
    Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add,smul_smul,
    Matrix.det_fin_two,sub_smul,mul_comm (j 1 0) (j 0 1),mul_comm (j 0 0) (j 1 1),
    mul_comm (j 0 0) (j 0 1),mul_comm (j 1 0) (j 1 1),
    show ∀ a, da 0 (j a 1)=da 1 (j a 0) from fun a => jac_mixed y hu a 0 1]
  abel
private def adj (j : Leaf) : Leaf := !![j 1 1,-j 0 1;-j 1 0,j 0 0]
private theorem adjJ (j : Leaf) : adj j*j=j.det • (1:Leaf) := by
  apply Matrix.ext; intro a b
  fin_cases a <;> fin_cases b <;> simp [adj,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
private theorem cof (j F : Leaf) :
    contraction (adj j*F*j)=j.transpose*contraction F*j := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [contraction,adj,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
theorem ricci_transition (y : I → ℝ) (hu : t (embed y)≠0) (g v q w : Leaf)
    (hq : q=pull y hu g) (gs : g.transpose=g) (qs : q.transpose=q) (gv : g*v=1) (wq : w*q=1) :
    leafRic (leafConn q w)=pull y hu (leafRic (leafConn g v)) := by
  let j := J y hu
  let m := (transition y hu).pull
  let C := leafConn g v
  let c := leafConn q w
  let B := fun i => weighted j i (fun a => (C a).map m)
  let F := (curvature C).map m
  have e : j*curvature c=(j.det • F)*j := (gauge j c B (connection_transition y hu g v q w hq gs qs gv wq)).trans
    (congrArg (fun a : Leaf => a*j) (weighted_curvature y hu C))
  let G := g.map m
  let p := w*(j.transpose*G)
  have pj : p*j=1 := by change (w*(j.transpose*G))*j=1; rw [Matrix.mul_assoc,← show q=j.transpose*G*j from hq,wq]
  have jp : j*p=1 := mul_eq_one_comm.mp pj
  have ap : j.det • p=adj j := by
    calc j.det • p=(j.det • (1:Leaf))*p := by rw [Matrix.smul_mul,Matrix.one_mul]
         _ = (adj j*j)*p := by rw [adjJ]
         _ = adj j := by rw [Matrix.mul_assoc,jp,Matrix.mul_one]
  have fc : curvature c=adj j*F*j := by
    calc curvature c=(p*j)*curvature c := by rw [pj,Matrix.one_mul]
         _=p*((j.det • F)*j) := by rw [Matrix.mul_assoc,e]
         _=adj j*F*j := by rw [← Matrix.mul_assoc,Matrix.mul_smul,← Matrix.smul_mul,ap]
  have cm : (contraction (curvature C)).map m=contraction F := by
    apply Matrix.ext; intro i k; fin_cases k <;> simp [contraction,F]
  change leafRic c=j.transpose*(leafRic C).map m*j
  rw [contract_leaf,contract_leaf,fc,cof,cm]
end Treelabs.LeafCurvatureTransition
