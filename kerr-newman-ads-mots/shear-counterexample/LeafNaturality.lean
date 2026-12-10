import TransitionDerivative
noncomputable section
namespace Treelabs.LeafNaturality
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.SeedCharts Treelabs.RadialGauss Treelabs.CollarFields
open Treelabs.Curvature Treelabs.GermPullback Treelabs.InversionGerm Treelabs.BackgroundOverlap Treelabs.TransitionDerivative
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
abbrev D := ConformalLeaf.jac
private theorem twice : 2*half=1 := by rw [two_mul]; change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
theorem connection_unique (g v : Leaf) (C : I → Leaf) (gs : g.transpose=g) (vg : v*g=1)
    (met : ∀ i,D i g=(C i).transpose*g+g*C i)
    (tor : ∀ i j k,C i k j=C j k i) : C=leafConn g v := by
  let L := fun a => g*C a
  have tr (i : I) : (C i).transpose*g=(L i).transpose := by rw [show L i=g*C i from rfl,Matrix.transpose_mul,gs]
  have h (a k j : I) : da a (g k j)=L a j k+L a k j := by
    have H := met a; rw [tr] at H; exact congrArg (fun M : Leaf => M k j) H
  have t (a b k : I) : L a k b=L b k a := by
    change (g*C a) k b=(g*C b) k a; simp only [Matrix.mul_apply,tor a b]
  have lo (a k b : I) : ConformalLeaf.low g k a b=L a k b := by
    change half*(da a (g k b)+da b (g k a)-da k (g a b))=_
    rw [h,h,h,t a k b,t b k a,t b a k]; linear_combination L a k b*twice
  funext a
  have hi : leafConn g v a=v*L a := by
    apply Matrix.ext; intro k b
    change (∑ j, v k j*ConformalLeaf.low g j a b)=_; simp only [lo,Matrix.mul_apply]
  rw [hi,show L a=g*C a from rfl,← Matrix.mul_assoc,vg,Matrix.one_mul]

theorem dMatrix_mul (i : I) (a b : Leaf) : D i (a*b)=D i a*b+a*D i b := by
  apply Matrix.ext; intro k j
  simp only [D,ConformalLeaf.jac,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,d_sum,d_mul,Finset.sum_add_distrib]
theorem dMatrix_transpose (i : I) (a : Leaf) : D i a.transpose=(D i a).transpose := rfl
def weighted (J : Leaf) (i : I) (v : I → Leaf) := ∑ a,J a i • v a
private theorem map_weight (J : Leaf) (i : I) (C : I → Leaf) (g : Leaf) :
    weighted J i (fun a => (C a).transpose*g+g*C a)=
      (weighted J i C).transpose*g+g*weighted J i C := by
  simp only [weighted,Fin.sum_univ_two,smul_add,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]; abel
theorem dMatrix_pull (y : I → ℝ) (hu : t (embed y)≠0) (a : Leaf) (i : I) :
    let m := (transition y hu).pull
    D i (a.map m)=weighted (J y hu) i (fun k => (D k a).map m) := by
  apply Matrix.ext; intro k b
  simp only [weighted,Fin.sum_univ_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa only [D,ConformalLeaf.jac,Matrix.map_apply,Matrix.of_apply,Fin.sum_univ_two] using angular_chain y hu (a k b) i
private theorem torsion_weight (j : Leaf) (B : I → Leaf) (tor : ∀ i k a,B i a k=B k a i) (i k a : I) :
    (weighted j i B*j) a k=(weighted j k B*j) a i := by
  simp only [weighted,Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,tor 1 0]; ring
/-- Transformation of the Levi-Civita connection in the form with the full
Jacobian on the upper index. All derivatives act on the chart functions. -/
theorem connection_transition (y : I → ℝ) (hu : t (embed y)≠0) (g v q w : Leaf)
    (hq : q=pull y hu g) (gs : g.transpose=g) (qs : q.transpose=q) (gv : g*v=1) (wq : w*q=1)
    (i : I) :
    let j := J y hu
    let m := (transition y hu).pull
    let C := fun a => (leafConn g v a).map m
    j*leafConn q w i=weighted j i C*j+D i j := by
  let j := J y hu
  let m := (transition y hu).pull
  let G := g.map m
  let C := fun a => (leafConn g v a).map m
  let B := fun i => weighted j i C
  let p := w*(j.transpose*G)
  have hq' : q=j.transpose*G*j := hq
  have pj : p*j=1 := by change (w*(j.transpose*G))*j=1; rw [Matrix.mul_assoc,← hq',wq]
  have jp : j*p=1 := mul_eq_one_comm.mp pj
  have Gs : G.transpose=G := congrArg (fun a : Leaf => a.map m) gs
  have met (i : I) : D i G=(B i).transpose*G+G*B i := by
    rw [show D i G=weighted j i (fun a => (D a g).map m) from dMatrix_pull y hu g i]
    have h (a : I) : (D a g).map m=(C a).transpose*G+G*C a := by
      rw [show D a g=(leafConn g v a).transpose*g+g*leafConn g v a from ConformalLeaf.metricity g v gs gv a]
      simp only [Matrix.map_add _ (map_add m),Matrix.map_mul]; rfl
    simp_rw [h]; exact map_weight j i C G
  let T := fun i => B i*j+D i j
  let Γ := fun i => p*T i
  have jt (i : I) : j*Γ i=T i := by change j*(p*T i)=_; rw [← Matrix.mul_assoc,jp,Matrix.one_mul]
  have tc (i k a : I) : C i a k=C k a i := congrArg m (ConformalLeaf.torsion g v gs i k a)
  have Ttor (i k a : I) : T i a k=T k a i := congrArg₂ (·+·) (torsion_weight j C tc i k a) (jac_mixed y hu a i k)
  have Γtor (i k a : I) : Γ i a k=Γ k a i := by
    change (p*T i) a k=(p*T k) a i; simp only [Matrix.mul_apply,Ttor i k]
  have Γmet (i : I) : D i q=(Γ i).transpose*q+q*Γ i := by
    rw [hq',dMatrix_mul,dMatrix_mul,dMatrix_transpose,met]
    have tx : (Γ i).transpose*j.transpose=(T i).transpose := by simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose (jt i)
    calc
      _ = (T i).transpose*G*j+j.transpose*G*T i := by
        simp only [T,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose]
        noncomm_ring
      _ = _ := by rw [← tx,← jt i]; noncomm_ring
  have eq := connection_unique q w Γ qs wq Γmet Γtor
  rw [← eq]; exact jt i
end Treelabs.LeafNaturality
