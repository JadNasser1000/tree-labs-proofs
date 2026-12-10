import InitialMatter

noncomputable section
namespace Treelabs.RadialGauss
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.SeedCharts Treelabs.GaussianRicci Treelabs.GaussianConstraints
open Treelabs.InitialConstraints Treelabs.InitialRestriction Treelabs.SeedTime
open scoped Matrix BigOperators
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
abbrev Leaf := Matrix I I A

def cut (Q : Spatial) : Leaf := Matrix.of fun i j => Q i.succ j.succ
def extend (q : Leaf) : Spatial :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (q i)))
def radial (q : Leaf) : Leaf := Matrix.of fun i j => d (sp 0) (q i j)
def shape (q : Leaf) := half • radial q
def leafConn (q v : Leaf) (b : I) : Leaf := Matrix.of fun a c =>
  ∑ k, v a k*(half*(d (sp b.succ) (q k c)+d (sp c.succ) (q k b)-d (sp k.succ) (q b c)))
def leafRic (γ : I → Leaf) : Leaf := Matrix.of fun i j =>
  ∑ a, (d (sp a.succ) (γ j a i)-d (sp j.succ) (γ a a i)+
    (∑ k, γ a a k*γ j k i)-(∑ k, γ j a k*γ a k i))

private theorem splitSum (f : Axis → A) : (∑ k, f k)=f 0+∑ i : I, f i.succ := Fin.sum_univ_succ f
private theorem rr (q : Leaf) : extend q 0 0=1 := rfl
private theorem ra (q : Leaf) (a : I) : extend q 0 a.succ=0 := rfl
private theorem ar (q : Leaf) (a : I) : extend q a.succ 0=0 := rfl
private theorem aa (q : Leaf) (a b : I) : extend q a.succ b.succ=q a b := rfl
private theorem d1 (a : Axis) : d (sp a) 1=0 := d_scalar _ 1

structure Split (Γ : Axis → Spatial) (γ : I → Leaf) (B M : Leaf) : Prop where
  rrr : Γ 0 0 0=0
  rra (a : I) : Γ 0 0 a.succ=0
  rar (a : I) : Γ 0 a.succ 0=0
  arr (a : I) : Γ a.succ 0 0=0
  raa (a b : I) : Γ 0 a.succ b.succ=M a b
  aar (a b : I) : Γ a.succ b.succ 0=M b a
  ara (a b : I) : Γ a.succ 0 b.succ= -B a b
  aaa (a b c : I) : Γ a.succ b.succ c.succ=γ a b c

theorem radial_connection (q v : Leaf) :
    Split (spatialConn (extend q) (extend v)) (leafConn q v) (shape q) (v*shape q) := by
  constructor
  all_goals intros
  all_goals simp only [spatialConn,Matrix.of_apply,splitSum,rr,ra,ar,aa,spatialLower,leafConn,
    Matrix.mul_apply,shape,radial,Matrix.smul_apply,smul_eq_mul,d_zero,d1,zero_mul,mul_zero,
    zero_add,add_zero,sub_zero,zero_sub,mul_neg,neg_zero,Finset.sum_const_zero,one_mul]

private theorem normalRic (Γ : Axis → Spatial) (γ : I → Leaf) (B M : Leaf) (h : Split Γ γ B M) :
    spatialRic Γ 0 0= -d (sp 0) M.trace-(M*M).trace := by
  change _= -d (sp 0) (∑ i, M i i) - ∑ i, ∑ j, M i j*M j i
  simp only [spatialRic,splitSum,h.rrr,h.rar,h.rra,h.arr,h.raa,h.aar,
    d_zero,d_sum,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,add_zero,sub_zero,zero_sub,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib]

private theorem tangentRic (Γ : Axis → Spatial) (γ : I → Leaf) (B M : Leaf)
    (h : Split Γ γ B M) (i j : I) :
    spatialRic Γ i.succ j.succ=leafRic γ i j-d (sp 0) (B j i)-M.trace*B j i+
      (B*M) j i+(M.transpose*B) j i := by
  have row (a : I) :
      (d (sp a.succ) (Γ j.succ a.succ i.succ)-d (sp j.succ) (Γ a.succ a.succ i.succ)+
      (∑ k, Γ a.succ a.succ k*Γ j.succ k i.succ)-(∑ k, Γ j.succ a.succ k*Γ a.succ k i.succ))=
      (d (sp a.succ) (γ j a i)-d (sp j.succ) (γ a a i)+
        (∑ k, γ a a k*γ j k i)-(∑ k, γ j a k*γ a k i))-
        M a a*B j i+M a j*B a i := by
    simp only [splitSum,h.aaa,h.aar,h.ara]; ring
  unfold spatialRic
  rw [splitSum]
  simp_rw [row]
  simp only [splitSum,h.ara,h.rra,h.rrr,h.rar,h.raa,h.arr,d_zero,d_neg,
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub,neg_mul,Finset.sum_const_zero,
    Finset.sum_neg_distrib,leafRic,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.trace,Matrix.diag_apply,Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

private theorem dproduct (U V : Leaf) : radial (U*V)=radial U*V+U*radial V := by
  apply Matrix.ext; intro i j
  simp only [radial,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,d_sum,d_mul,Finset.sum_add_distrib]
private theorem done : radial 1=0 := by
  apply Matrix.ext; intro i j
  change d (sp 0) ((1:Leaf) i j)=0
  rw [Matrix.one_apply]; split_ifs
  · exact d1 _
  · exact d_zero _
private theorem double_half : (2:A)*half=1 := by
  rw [two_mul]; change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
private theorem trace_deriv (v q : Leaf) (qi : q*v=1) (iq : v*q=1) :
    let B := shape q
    let M := v*B
    d (sp 0) M.trace= -2*(M*M).trace+(v*radial B).trace := by
  let B := shape q
  let M := v*B
  have dq : radial q=(2:A) • B := by
    change _=(2:A) • (half • radial q); rw [smul_smul,double_half,one_smul]
  have inv : radial v= -(v*radial q*v) := by
    have e := congrArg radial iq
    rw [dproduct,done] at e
    have h := congrArg (fun N : Leaf => N*v) e
    simp only [Matrix.add_mul,Matrix.mul_assoc,qi,Matrix.mul_one,Matrix.zero_mul] at h
    rw [Matrix.mul_assoc]; exact eq_neg_of_add_eq_zero_left h
  have deriv : d (sp 0) M.trace=(radial M).trace := by
    unfold Matrix.trace; rw [d_sum]; rfl
  dsimp only
  rw [show d (sp 0) (v*B).trace=(radial (v*B)).trace from deriv,dproduct,inv,dq]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.neg_mul,Matrix.trace_add,Matrix.trace_neg,
    Matrix.trace_smul,smul_eq_mul,neg_mul,Matrix.mul_assoc,B]

/-- Scalar curvature of the radial metric computed from its Christoffel symbols. -/
theorem radial_gauss (q v : Leaf) (qs : q.transpose=q) (vs : v.transpose=v) (qi : q*v=1) (iq : v*q=1) :
    let B := shape q
    let M := v*B
    (extend v*intrinsic (extend q) (extend v)).trace=
      (v*leafRic (leafConn q v)).trace-2*d (sp 0) M.trace-M.trace^2-(M*M).trace := by
  let B := shape q
  let M := v*B
  let γ := leafConn q v
  let Γ := spatialConn (extend q) (extend v)
  let T := intrinsic (extend q) (extend v)
  let U := cut T
  have symB : B.transpose=B := by
    apply Matrix.ext; intro i j
    change half*d (sp 0) (q j i)=half*d (sp 0) (q i j)
    rw [show q j i=q i j from congrArg (fun S : Leaf => S i j) qs]
  have bm : M.transpose*B=B*M := by
    simp only [M,Matrix.transpose_mul,symB,vs,Matrix.mul_assoc]
  have sbm : (B*M).transpose=(B*M) := by rw [Matrix.transpose_mul,symB,bm]
  have de (i j : I) : B j i=B i j := congrArg (fun S : Leaf => S i j) symB
  have bmde (i j : I) : (B*M) j i=(B*M) i j := congrArg (fun S : Leaf => S i j) sbm
  have split := radial_connection q v
  have u : U=leafRic γ-radial B-M.trace • B+(B*M)+(B*M) := by
    apply Matrix.ext; intro i j
    have h := tangentRic Γ γ B M split i j
    rw [bm,de,bmde] at h
    exact h
  have rr' : T 0 0= -d (sp 0) M.trace-(M*M).trace := normalRic Γ γ B M split
  have traceEq : (extend v*T).trace=T 0 0+(v*U).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,splitSum,rr,ra,ar,aa,cut,U,Matrix.of_apply,
      one_mul,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
  change (extend v*T).trace=_
  rw [traceEq,rr',u,Matrix.mul_add,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.trace_add,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_smul,← Matrix.mul_assoc v B M]
  have h : d (sp 0) M.trace= -2*(M*M).trace+(v*radial B).trace := trace_deriv v q qi iq
  change (-d (sp 0) M.trace-(M*M).trace)+
    ((v*leafRic γ).trace-(v*radial B).trace-M.trace*M.trace+(M*M).trace+(M*M).trace)=_
  change _=(v*leafRic γ).trace-2*d (sp 0) M.trace-M.trace^2-(M*M).trace
  linear_combination h
theorem init_blocks (n : Bool) (y : I → ℝ) :
    let u := data n y
    metric u=extend (cut (metric u)) ∧ inverse u=extend (cut (inverse u)) := by
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem cut_facts (n : Bool) (y : I → ℝ) :
    let u := data n y
    let q := cut (metric u)
    let v := cut (inverse u)
    q.transpose=q ∧ v.transpose=v ∧ q*v=1 ∧ v*q=1 := by
  let u := data n y
  let Q := metric u
  let W := inverse u
  let q := cut Q
  let v := cut W
  obtain ⟨qs,_,qi,vs,iq⟩ := metric_facts n y
  obtain ⟨hQ,hW⟩ := init_blocks n y
  have qmap : (G n y).map restrict=Q := by apply Matrix.ext; intro i j; exact seed_data n y _
  have wmap : (V n y).map restrict=W := by apply Matrix.ext; intro i j; exact seed_data n y _
  have sym (S : Spatial) (h : S.transpose=S) : (cut (S.map restrict)).transpose=cut (S.map restrict) := by
    apply Matrix.ext; intro i j; exact congrArg restrict (congrArg (fun U : Spatial => U i.succ j.succ) h)
  have prod (S T : Spatial) (h : S*T=1) : S.map restrict*T.map restrict=1 := by
    apply Matrix.ext; intro i j
    have eq := congrArg restrict (congrArg (fun U : Spatial => U i j) h)
    change restrict (∑ k, S i k*T k j)=restrict ((1:Spatial) i j) at eq
    have e : restrict ((1:Spatial) i j)=(1:Spatial) i j := by rw [Matrix.one_apply]; split_ifs <;> simp
    rw [e,map_sum] at eq; simpa only [Matrix.mul_apply,Matrix.map_apply,map_mul] using eq
  have proj (p r : Leaf) (h : extend p*extend r=1) : p*r=1 := by
    apply Matrix.ext; intro i j
    have e := congrArg (fun U : Spatial => U i.succ j.succ) h
    simpa only [Matrix.mul_apply,splitSum,ar,ra,aa,zero_mul,zero_add,Matrix.one_apply,
      Fin.succ_inj] using e
  have pq : Q*W=1 := by rw [← qmap,← wmap]; exact prod _ _ qi
  have pw : W*Q=1 := by rw [← qmap,← wmap]; exact prod _ _ iq
  have qt : q.transpose=q := by unfold q; rw [← qmap]; exact sym _ qs
  have vt : v.transpose=v := by unfold v; rw [← wmap]; exact sym _ vs
  have eqQ : Q=extend q := hQ
  have eqW : W=extend v := hW
  rw [eqQ,eqW] at pq pw
  exact ⟨qt,vt,proj _ _ pq,proj _ _ pw⟩

/-- The radial scalar-curvature identity on the actual initial data in
both stereographic charts, with H read from the solved collar equations. -/
theorem seed_radial_gauss (n : Bool) (y : I → ℝ) :
    let u := data n y
    let Q := metric u
    let W := inverse u
    let q := cut Q
    let v := cut W
    let H := lift (slice n y .h) (joint_collar n y .h)
    let M := v*shape q
    (W*intrinsic Q W).trace=(v*leafRic (leafConn q v)).trace-2*d (sp 0) H-H^2-(M*M).trace := by
  let u := data n y
  let Q := metric u
  let W := inverse u
  let q := cut Q
  let v := cut W
  let H := lift (slice n y .h) (joint_collar n y .h)
  obtain ⟨qs,vs,qi,iq⟩ := cut_facts n y
  obtain ⟨hQ,hW⟩ := init_blocks n y
  have eqQ : Q=extend q := hQ
  have eqW : W=extend v := hW
  have tr : (extend v*VolumeDensity.derivativeMatrix (sp 0) (extend q)).trace=(v*radial q).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,splitSum,rr,ra,ar,aa,VolumeDensity.derivativeMatrix,
      radial,Matrix.of_apply,d1,d_zero,zero_mul,mul_zero,zero_add,add_zero,Finset.sum_const_zero]
  have mean : half*(W*VolumeDensity.derivativeMatrix (sp 0) Q).trace=H := initial_radial_mean n y
  rw [eqQ,eqW,tr] at mean
  have tm : (v*shape q).trace=H := by simpa only [shape,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] using mean
  have solved := radial_gauss q v qs vs qi iq
  change (W*intrinsic Q W).trace=(v*leafRic (leafConn q v)).trace-2*d (sp 0) H-H^2-_
  rw [eqQ,eqW,← tm]; exact solved
end Treelabs.RadialGauss
