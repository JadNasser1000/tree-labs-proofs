import RadialGauss
noncomputable section
namespace Treelabs.ConformalLeaf
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.SeedCharts Treelabs.Curvature Treelabs.RadialGauss
open scoped BigOperators Matrix
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
abbrev D (a : I) := d (sp a.succ)
def low (g : Leaf) (k a b : I) := half*(D a (g k b)+D b (g k a)-D k (g a b))
def up (v : Leaf) (p : I → A) := v *ᵥ p
def dotg (g : Leaf) (w : I → A) := g *ᵥ w
def aug (γ : I → Leaf) (g : Leaf) (p w : I → A) (a : I) : Leaf := Matrix.of fun k b =>
  γ a k b+(if k=a then p b else 0)+(if k=b then p a else 0)-g a b*w k
def lap (v : Leaf) (γ : I → Leaf) (p : I → A) :=
  ∑ a, ∑ b, v a b*(D a (p b)-∑ k, γ a k b*p k)
def jac (e : I) (g : Leaf) : Leaf := Matrix.of fun a b => D e (g a b)
private theorem twice : 2*half=1 := by rw [two_mul]; change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num

theorem metricity (g v : Leaf) (gs : g.transpose=g) (gi : g*v=1) (e : I) :
    jac e g=(leafConn g v e).transpose*g+g*leafConn g v e := by
  let L : Leaf := Matrix.of fun a b => low g a e b
  have gL : g*leafConn g v e=L := by
    change g*(v*L)=L
    rw [← Matrix.mul_assoc,gi,Matrix.one_mul]
  have h := congrArg Matrix.transpose gL
  rw [Matrix.transpose_mul,gs] at h
  rw [gL,h]
  apply Matrix.ext; intro a b
  have sy (a b : I) : g b a=g a b := congrArg (fun T : Leaf => T a b) gs
  simp only [jac,L,low,Matrix.add_apply,Matrix.transpose_apply,Matrix.of_apply,sy a b,sy a e,sy b e]
  linear_combination -(D e (g a b))*twice

theorem torsion (g v : Leaf) (gs : g.transpose=g) (a b k : I) : leafConn g v a k b=leafConn g v b k a := by
  simp only [leafConn,Matrix.of_apply,show g b a=g a b from congrArg (fun m : Leaf => m a b) gs]
  apply Finset.sum_congr rfl; intro j _; ring

theorem scaled_connection (g v : Leaf) (z r : A) (p : I → A) (rz : r*z=1) (ig : v*g=1)
    (dg : ∀ a, D a z=2*z*p a) :
    leafConn (z • g) (r • v)=aug (leafConn g v) g p (up v p) := by
  funext a; apply Matrix.ext; intro k b
  have each (l : I) : low (z • g) l a b=z*(low g l a b+(p a*g l b+p b*g l a-p l*g a b)) := by
    simp only [low,Matrix.smul_apply,smul_eq_mul,D,d_mul,show ∀ i, d (sp i.succ) z=2*z*p i from dg]
    linear_combination z*(p a*g l b+p b*g l a-p l*g a b)*twice
  have term (l : I) : (r*v k l)*low (z • g) l a b=
      v k l*low g l a b+p a*(v k l*g l b)+p b*(v k l*g l a)-g a b*(v k l*p l) := by
    rw [each]
    calc (r*v k l)*(z*_)= (r*z)*(v k l*(low g l a b+(p a*g l b+p b*g l a-p l*g a b))) := by ring
         _ = _ := by rw [rz,one_mul]; ring
  have dot (a b : I) : (∑ l, v a l*g l b)=(1:Leaf) a b := congrArg (fun T : Leaf => T a b) ig
  change (∑ l, (r*v k l)*low (z • g) l a b)=(∑ l, v k l*low g l a b)+_+_-_
  simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,dot,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,up,Matrix.mulVec,dotProduct]; ring

def divVec (γ : I → Leaf) (w : I → A) := ∑ a, (D a (w a)+∑ k, γ a a k*w k)
def covectorD (γ : I → Leaf) (p : I → A) (a b : I) := D a (p b)-∑ k, γ a k b*p k

private theorem ric_change (g : Leaf) (γ : I → Leaf) (w : I → A)
    (gs : g.transpose=g) (tor : ∀ a b k, γ a k b=γ b k a)
    (met : ∀ e, jac e g=(γ e).transpose*g+g*γ e) (i j : I) :
    let p := dotg g w
    leafRic (aug γ g p w) i j=leafRic γ i j+
      covectorD γ p i j-covectorD γ p j i-g i j*divVec γ w := by
  have md (e a b : I) : D e (g a b)=∑ k, γ e k a*g k b+∑ k, g a k*γ e k b :=
    congrArg (fun m : Leaf => m a b) (met e)
  have sy : g 1 0=g 0 1 := congrArg (fun m : Leaf => m 0 1) gs
  have t0 := tor 1 0 0
  have t1 := tor 1 0 1
  have m0 (a b : I) : d (sp 1) (g a b)=_ := md 0 a b
  have m1 (a b : I) : d (sp 2) (g a b)=_ := md 1 a b
  fin_cases i <;> fin_cases j <;>
    simp [leafRic,aug,divVec,covectorD,dotg,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      D,d_add,d_sub,d_mul,d_zero,show ∀ e a b, d (sp e.succ) (g a b)=_ from md,m0,m1,sy,t0,t1] <;> ring

theorem contracted (g v : Leaf) (γ : I → Leaf) (p w : I → A)
    (ig : v*g=1)
    (pw : dotg g w=p) (met : ∀ e, jac e g=(γ e).transpose*g+g*γ e) :
    lap v γ p=divVec γ w := by
  let J (e : I) (k : I) := D e (w k)+∑ l, γ e k l*w l
  have cv (a b : I) : covectorD γ p a b=∑ k, g b k*J a k := by
    rw [← pw]
    have md (i j : I) : D a (g i j)=∑ k, γ a k i*g k j+∑ k, g i k*γ a k j :=
      congrArg (fun m : Leaf => m i j) (met a)
    simp only [covectorD,dotg,Matrix.mulVec,dotProduct,D,d_sum,d_mul,show ∀ i j, d (sp a.succ) (g i j)=_ from md,
      J,Fin.sum_univ_two,mul_add,add_mul]
    simp only [d_add,d_mul,show ∀ i j, d (sp a.succ) (g i j)=_ from md,Fin.sum_univ_two]; ring
  change (∑ a, ∑ b, v a b*covectorD γ p a b)=_
  simp_rw [cv]
  have each (a : I) : (∑ b, v a b*∑ k, g b k*J a k)=J a a := by
    change (v *ᵥ (g *ᵥ J a)) a=_
    rw [Matrix.mulVec_mulVec,ig,Matrix.one_mulVec]
  simp only [each,J,divVec]

theorem scaled_curvature (g v : Leaf) (z r : A) (p : I → A)
    (gi : g*v=1) (ig : v*g=1) (gs : g.transpose=g) (vs : v.transpose=v)
    (rz : r*z=1) (dg : ∀ a, D a z=2*z*p a) :
    ((r • v)*leafRic (leafConn (z • g) (r • v))).trace=
      r*((v*leafRic (leafConn g v)).trace-2*lap v (leafConn g v) p) := by
  let γ := leafConn g v
  let w := up v p
  have pw : dotg g w=p := by simp only [dotg,w,up,Matrix.mulVec_mulVec,gi,Matrix.one_mulVec]
  have met := metricity g v gs gi
  have rc (i j : I) := ric_change g γ w gs (torsion g v gs) met i j
  simp only [pw] at rc
  have div := contracted g v γ p w ig pw met
  let S : Leaf := Matrix.of (covectorD γ p)
  have e : leafRic (aug γ g p w)=leafRic γ+S-S.transpose-divVec γ w • g := by
    apply Matrix.ext; intro i j; simpa only [Matrix.sub_apply,Matrix.add_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,S,Matrix.of_apply,mul_comm (divVec γ w)] using rc i j
  have sk : (v*S.transpose).trace=(v*S).trace := by
    rw [← Matrix.trace_transpose (v*S.transpose),Matrix.transpose_mul,Matrix.transpose_transpose,vs,Matrix.trace_mul_comm]
  rw [scaled_connection _ _ _ _ _ rz ig dg]
  change (r • v * leafRic (aug γ g p w)).trace=_
  rw [e,Matrix.smul_mul,Matrix.trace_smul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,sk,ig,← div]
  simp only [Matrix.trace_one,Fintype.card_fin,smul_eq_mul,Nat.cast_ofNat]; ring
end Treelabs.ConformalLeaf
