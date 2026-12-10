import GaussianRicci
noncomputable section
namespace Treelabs.SpatialNaturality
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.GaussianRicci
open scoped Matrix BigOperators
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

/-! Tensor naturality of the three-dimensional Levi-Civita connection and
Ricci tensor for a change of chart acting on analytic germs. -/
def Dm (a : Axis) (M : Spatial) : Spatial := Matrix.of fun i j => d (sp a) (M i j)
def weighted (H : Spatial) (i : Axis) (C : Axis → Spatial) : Spatial := ∑ a, H a i • C a
private theorem twice : 2*half=1 := by rw [two_mul]; change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
theorem Dm_mul (a : Axis) (M N : Spatial) : Dm a (M*N)=Dm a M*N+M*Dm a N := by
  apply Matrix.ext; intro k j
  simp only [Dm,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,d_sum,d_mul,Finset.sum_add_distrib]
theorem Dm_add (a : Axis) (M N : Spatial) : Dm a (M+N)=Dm a M+Dm a N := by
  apply Matrix.ext; intro k b; exact d_add _ _ _
theorem Dm_sub (a : Axis) (M N : Spatial) : Dm a (M-N)=Dm a M-Dm a N := by
  apply Matrix.ext; intro k b; exact d_sub _ _ _
theorem Dm_smul (a : Axis) (c : A) (M : Spatial) : Dm a (c • M)=d (sp a) c • M+c • Dm a M := by
  apply Matrix.ext; intro k b; exact d_mul _ _ _
theorem Dm_transpose (a : Axis) (M : Spatial) : Dm a M.transpose=(Dm a M).transpose := rfl
theorem Dm_comm (a b : Axis) (M : Spatial) : Dm a (Dm b M)=Dm b (Dm a M) := by
  apply Matrix.ext; intro i j; exact commute _ _ _
theorem Dm_one (a : Axis) : Dm a (1:Spatial)=0 := by
  apply Matrix.ext; intro i j
  by_cases h : i=j
  · subst h; simp only [Dm,Matrix.of_apply,Matrix.one_apply_eq,Matrix.zero_apply]; exact d_scalar _ 1
  · simp only [Dm,Matrix.of_apply,Matrix.one_apply_ne h,Matrix.zero_apply]; exact d_zero _

/-- Chain rule, symmetric second derivatives and invertibility of a chart change. -/
structure Change (φ : A →+* A) (H P : Spatial) : Prop where
  chain : ∀ a x, d (sp a) (φ x)=∑ c, H c a*φ (d (sp c) x)
  mixed : ∀ a b c, d (sp a) (H c b)=d (sp b) (H c a)
  left : P*H=1
  right : H*P=1

theorem metricity (g v : Spatial) (gs : g.transpose=g) (gi : g*v=1) (e : Axis) :
    Dm e g=(spatialConn g v e).transpose*g+g*spatialConn g v e := by
  let L : Spatial := Matrix.of fun a b => spatialLower g a e b
  have gL : g*spatialConn g v e=L := by
    change g*(v*L)=L
    rw [← Matrix.mul_assoc,gi,Matrix.one_mul]
  have h := congrArg Matrix.transpose gL
  rw [Matrix.transpose_mul,gs] at h
  rw [gL,h]
  apply Matrix.ext; intro a b
  have sy (a b : Axis) : g b a=g a b := congrArg (fun T : Spatial => T a b) gs
  simp only [Dm,L,spatialLower,Matrix.add_apply,Matrix.transpose_apply,Matrix.of_apply,sy a b,sy a e,sy b e]
  linear_combination -(d (sp e) (g a b))*twice
theorem torsion (g v : Spatial) (gs : g.transpose=g) (a b k : Axis) :
    spatialConn g v a k b=spatialConn g v b k a := by
  simp only [spatialConn,spatialLower,Matrix.of_apply,show g b a=g a b from congrArg (fun m : Spatial => m a b) gs]
  apply Finset.sum_congr rfl; intro j _; ring
theorem connection_unique (g v : Spatial) (C : Axis → Spatial) (gs : g.transpose=g) (vg : v*g=1)
    (met : ∀ i, Dm i g=(C i).transpose*g+g*C i)
    (tor : ∀ i j k, C i k j=C j k i) : C=spatialConn g v := by
  let L := fun a => g*C a
  have tr (i : Axis) : (C i).transpose*g=(L i).transpose := by rw [show L i=g*C i from rfl,Matrix.transpose_mul,gs]
  have h (a k j : Axis) : d (sp a) (g k j)=L a j k+L a k j := by
    have H := met a; rw [tr] at H; exact congrArg (fun M : Spatial => M k j) H
  have t (a b k : Axis) : L a k b=L b k a := by
    change (g*C a) k b=(g*C b) k a; simp only [Matrix.mul_apply,tor a b]
  have lo (a k b : Axis) : spatialLower g k a b=L a k b := by
    change half*(d (sp a) (g k b)+d (sp b) (g k a)-d (sp k) (g a b))=_
    rw [h,h,h,t a k b,t b k a,t b a k]; linear_combination L a k b*twice
  funext a
  have hi : spatialConn g v a=v*L a := by
    apply Matrix.ext; intro k b
    change (∑ j, v k j*spatialLower g j a b)=_; simp only [lo,Matrix.mul_apply]
  rw [hi,show L a=g*C a from rfl,← Matrix.mul_assoc,vg,Matrix.one_mul]

private theorem map_weight (H : Spatial) (i : Axis) (C : Axis → Spatial) (g : Spatial) :
    weighted H i (fun a => (C a).transpose*g+g*C a)=
      (weighted H i C).transpose*g+g*weighted H i C := by
  simp only [weighted,Fin.sum_univ_three,smul_add,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]; abel
theorem Dm_pull {φ : A →+* A} {H P : Spatial} (ch : Change φ H P) (M : Spatial) (i : Axis) :
    Dm i (M.map φ)=weighted H i (fun k => (Dm k M).map φ) := by
  apply Matrix.ext; intro k b
  simp only [weighted,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Dm,Matrix.map_apply,Matrix.of_apply]
  exact ch.chain i (M k b)
private theorem torsion_weight (H : Spatial) (B : Axis → Spatial) (tor : ∀ i k a,B i a k=B k a i) (i k a : Axis) :
    (weighted H i B*H) a k=(weighted H k B*H) a i := by
  simp only [weighted,Matrix.mul_apply,Fin.sum_univ_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    tor 1 0,tor 2 0,tor 2 1]; ring
/-- Transformation of the Levi-Civita connection with the full Jacobian on the upper index. -/
theorem connection_transition {φ : A →+* A} {H P : Spatial} (ch : Change φ H P) (g v q w : Spatial)
    (hq : q=H.transpose*g.map φ*H) (gs : g.transpose=g) (qs : q.transpose=q) (gv : g*v=1) (wq : w*q=1)
    (i : Axis) :
    H*spatialConn q w i=weighted H i (fun a => (spatialConn g v a).map φ)*H+Dm i H := by
  let G := g.map φ
  let C := fun a => (spatialConn g v a).map φ
  let B := fun i => weighted H i C
  let p := w*(H.transpose*G)
  have pj : p*H=1 := by change (w*(H.transpose*G))*H=1; rw [Matrix.mul_assoc,← hq,wq]
  have jp : H*p=1 := mul_eq_one_comm.mp pj
  have Gs : G.transpose=G := congrArg (fun a : Spatial => a.map φ) gs
  have met (i : Axis) : Dm i G=(B i).transpose*G+G*B i := by
    rw [show Dm i G=weighted H i (fun a => (Dm a g).map φ) from Dm_pull ch g i]
    have h (a : Axis) : (Dm a g).map φ=(C a).transpose*G+G*C a := by
      rw [show Dm a g=(spatialConn g v a).transpose*g+g*spatialConn g v a from metricity g v gs gv a]
      simp only [Matrix.map_add _ (map_add φ),Matrix.map_mul]; rfl
    simp_rw [h]; exact map_weight H i C G
  let T := fun i => B i*H+Dm i H
  let Γ := fun i => p*T i
  have jt (i : Axis) : H*Γ i=T i := by change H*(p*T i)=_; rw [← Matrix.mul_assoc,jp,Matrix.one_mul]
  have tc (i k a : Axis) : C i a k=C k a i := congrArg φ (torsion g v gs i k a)
  have Ttor (i k a : Axis) : T i a k=T k a i :=
    congrArg₂ (·+·) (torsion_weight H C tc i k a) (ch.mixed i k a)
  have Γtor (i k a : Axis) : Γ i a k=Γ k a i := by
    change (p*T i) a k=(p*T k) a i; simp only [Matrix.mul_apply,Ttor i k]
  have Γmet (i : Axis) : Dm i q=(Γ i).transpose*q+q*Γ i := by
    rw [hq,Dm_mul,Dm_mul,Dm_transpose,met]
    have tx : (Γ i).transpose*H.transpose=(T i).transpose := by
      simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose (jt i)
    calc
      _ = (T i).transpose*G*H+H.transpose*G*T i := by
        simp only [T,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose]
        noncomm_ring
      _ = _ := by rw [← tx,← jt i]; noncomm_ring
  have eq := connection_unique q w Γ qs wq Γmet (fun i j k => Γtor i j k)
  rw [← eq]; exact jt i

def curvature (C : Axis → Spatial) (a b : Axis) : Spatial := Dm a (C b)-Dm b (C a)+C a*C b-C b*C a
theorem ric_curvature (C : Axis → Spatial) (i j : Axis) : spatialRic C i j=∑ a, curvature C a j a i := by
  simp only [spatialRic,curvature,Dm,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply]
theorem gauge (H : Spatial) (C B : Axis → Spatial) (h : ∀ a, H*C a=B a*H+Dm a H) (a b : Axis) :
    H*curvature C a b=curvature B a b*H := by
  have dj (a b : Axis) : H*Dm a (C b)=Dm a (B b)*H+B b*Dm a H+Dm a (Dm b H)-Dm a H*C b := by
    have e := congrArg (Dm a) (h b)
    rw [Dm_mul,Dm_add,Dm_mul] at e; rw [← e]; abel
  have cross (a b : Axis) : (B a*H)*C b=(B a*B b)*H+B a*Dm b H := by
    rw [Matrix.mul_assoc,h,Matrix.mul_add,Matrix.mul_assoc]
  simp only [curvature,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,← Matrix.mul_assoc,
    dj,h a,h b,Matrix.add_mul,cross,Dm_comm a b H]; abel
theorem weighted_curvature {φ : A →+* A} {H P : Spatial} (ch : Change φ H P) (C : Axis → Spatial) (a b : Axis) :
    curvature (fun i => weighted H i (fun c => (C c).map φ)) a b=
      ∑ c, ∑ e, (H c a*H e b) • (curvature C c e).map φ := by
  let c := fun a => (C a).map φ
  let dc := fun i a => (Dm i (C a)).map φ
  have deriv (a b : Axis) : Dm a (c b)=H 0 a • dc 0 b+H 1 a • dc 1 b+H 2 a • dc 2 b :=
    (Dm_pull ch (C b) a).trans (Fin.sum_univ_three _)
  have mapC (x z : Axis) : (curvature C x z).map φ=dc x z-dc z x+c x*c z-c z*c x := by
    apply Matrix.ext; intro i j
    simp only [curvature,dc,c,Matrix.map_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,
      map_sub,map_add,map_sum,map_mul]
  change curvature (fun i => weighted H i c) a b=_
  simp only [mapC]
  simp only [curvature,weighted,Fin.sum_univ_three,Dm_add,Dm_smul,deriv,
    Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add,smul_smul,
    ch.mixed a b 0,ch.mixed a b 1,ch.mixed a b 2]
  module
theorem contract {H P : Spatial} (hp : H*P=1) (N : Axis → Spatial) (Q : Spatial) (i : Axis) :
    (∑ a, (P*(weighted H a N*Q)) a i)=∑ x, (N x*Q) x i := by
  have lin (a : Axis) : P*(weighted H a N*Q)=∑ x, H x a • (P*(N x*Q)) := by
    simp only [weighted,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  simp only [lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
  have e := congrFun (congrFun (show H*(P*(N x*Q))=N x*Q by rw [← Matrix.mul_assoc,hp,Matrix.one_mul]) x) i
  rw [Matrix.mul_apply] at e; exact e
/-- The Ricci tensor of the transformed metric is the transformed Ricci tensor. -/
theorem ricci_transition {φ : A →+* A} {H P : Spatial} (ch : Change φ H P) (g v q w : Spatial)
    (hq : q=H.transpose*g.map φ*H) (gs : g.transpose=g) (qs : q.transpose=q) (gv : g*v=1) (wq : w*q=1) :
    (Matrix.of (spatialRic (spatialConn q w)) : Spatial)=
      H.transpose*(Matrix.of (spatialRic (spatialConn g v)) : Spatial).map φ*H := by
  let C := spatialConn g v
  let B := fun i => weighted H i (fun a => (C a).map φ)
  let F := fun x z => (curvature C x z).map φ
  have fc (a b : Axis) : curvature (spatialConn q w) a b=P*(weighted H a (fun x => ∑ z, H z b • F x z)*H) := by
    have e : H*curvature (spatialConn q w) a b=(∑ x, ∑ z, (H x a*H z b) • F x z)*H :=
      (gauge H (spatialConn q w) B (connection_transition ch g v q w hq gs qs gv wq) a b).trans
        (congrArg (fun X : Spatial => X*H) (weighted_curvature ch C a b))
    have w : weighted H a (fun x => ∑ z, H z b • F x z)=∑ x, ∑ z, (H x a*H z b) • F x z := by
      simp only [weighted,Finset.smul_sum,smul_smul]
    rw [w,← e,← Matrix.mul_assoc,ch.left,Matrix.one_mul]
  apply Matrix.ext; intro i j
  rw [Matrix.of_apply,ric_curvature]
  simp only [fc]
  rw [contract ch.right]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,Matrix.of_apply,ric_curvature,
    Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_add,F,C,Fin.sum_univ_three]
  ring
end Treelabs.SpatialNaturality
