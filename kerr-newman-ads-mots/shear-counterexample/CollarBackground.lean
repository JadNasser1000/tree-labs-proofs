import CollarFields
import ConformalLeaf
noncomputable section
namespace Treelabs.CollarBackground
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedCharts Treelabs.RadialGauss
open Treelabs.SeedTime Treelabs.InitialRestriction Treelabs.InitialConstraints Treelabs.CollarFields
open Treelabs.Cauchy Treelabs.CollarProgram Filter
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false
def functions : Subring JField where
  carrier := {f | AnalyticAt ℂ f 0}
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const
  add_mem' := fun hx hy => hx.add hy
  mul_mem' := fun hx hy => hx.mul hy
  neg_mem' := fun hx => hx.neg
abbrev B := ↥functions
def ev : B →+* A where
  toFun f := read f.val f.property
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
def const (z : ℂ) : B := ⟨fun _ => z,analyticAt_const⟩
def ang (i : I) (f : B) : B := ⟨tangD i f.val,by
  change AnalyticAt ℂ (tangD i f.val) 0
  simpa only [← show diff (dir i.succ) f.val=tangD i f.val from by rw [dir_succ]; rfl] using analytic_diff (dir i.succ) f.property⟩
def normal (f : B) : B := ⟨radialD f.val,by
  change AnalyticAt ℂ (radialD f.val) 0
  simpa only [← show diff (dir 0) f.val=radialD f.val from by rw [dir_zero]; rfl] using analytic_diff (dir 0) f.property⟩
theorem ev_ang (i : I) (f : B) : ev (ang i f)=da i (ev f) := (read_tang i _ f.property).choose_spec
theorem ev_normal (f : B) : ev (normal f)=dr (ev f) := (read_rad _ f.property).choose_spec
def coefficients (n : Bool) (y : I → ℝ) : Coeffs B :=
  let b := prescribed n y
  let h := (prescribed_data_analytic n y).1
  ⟨fun i j => ⟨b.metric i j,h.1 i j⟩,fun i j => ⟨b.inv i j,h.2.1 i j⟩,
   fun k i j => ⟨b.conn k i j,h.2.2.1 k i j⟩,⟨b.scalar,h.2.2.2.1⟩,
   fun i j => ⟨b.velocity i j,h.2.2.2.2.1 i j⟩,
   fun i j => ⟨b.tangential i j,h.2.2.2.2.2 i j⟩,b.cosmological⟩
abbrev bg (n : Bool) (y : I → ℝ) := coeffs (prescribed n y)
abbrev g (n : Bool) (y : I → ℝ) : Leaf := Matrix.of (bg n y).metric
abbrev v (n : Bool) (y : I → ℝ) : Leaf := Matrix.of (bg n y).inv
def gamma (n : Bool) (y : I → ℝ) (a : I) : Leaf := Matrix.of fun k b => (bg n y).conn k a b
def vel (n : Bool) (y : I → ℝ) : Leaf := Matrix.of (bg n y).velocity
theorem coeff_values (n : Bool) (y : I → ℝ) :
    let F := coefficients n y
    let b := bg n y
    (∀ i j, ev (F.metric i j)=b.metric i j) ∧ (∀ i j, ev (F.inv i j)=b.inv i j) ∧
    (∀ k i j, ev (F.conn k i j)=b.conn k i j) ∧ ev F.scalar=b.scalar ∧
    (∀ i j,ev (F.velocity i j)=b.velocity i j) ∧ ∀ i j, ev (F.tangential i j)=b.tangential i j := by
  obtain ⟨hm,hi,hc,hR,hV,hT⟩ := (prescribed_data_analytic n y).1
  exact ⟨fun i j => (coef_eq _ (hm i j)).symm,fun i j => (coef_eq _ (hi i j)).symm,
    fun k i j => (coef_eq _ (hc k i j)).symm,(coef_eq _ hR).symm,
    fun i j => (coef_eq _ (hV i j)).symm,fun i j => (coef_eq _ (hT i j)).symm⟩
private def twoSum {α : Type} [Add α] (f : I → α) := f 0+f 1
theorem background_connection (n : Bool) (y : I → ℝ) :
    gamma n y=leafConn (g n y) (v n y) := by
  let F := coefficients n y
  obtain ⟨hm,hi,hc,_,_,_⟩ := coeff_values n y
  funext a; apply Matrix.ext; intro k b
  have alg : F.conn k a b=twoSum (fun l => F.inv k l*(const (1/2)*
      (ang a (F.metric l b)+ang b (F.metric l a)-ang l (F.metric a b)))) := by
    apply Subtype.ext; funext p
    have calc2 (x y : I → ℂ) : tr2 (fun l => x l*y l/2)=x 0*((1/2)*y 0)+x 1*((1/2)*y 1) := by unfold tr2; ring
    exact calc2 (fun l => (prescribed n y).inv k l p)
      (fun l => tangD a ((prescribed n y).metric l b) p+tangD b ((prescribed n y).metric l a) p-
        tangD l ((prescribed n y).metric a b) p)
  have e := congrArg ev alg
  dsimp only [F] at e
  change (bg n y).conn k a b = ∑ l, (bg n y).inv k l*(Curvature.half*(da a ((bg n y).metric l b)+
    da b ((bg n y).metric l a)-da l ((bg n y).metric a b))) 
  simpa only [twoSum,map_add,map_sub,map_mul,ev_ang,show ev (const (1/2))=Curvature.half from rfl,
    Fin.sum_univ_two,hm,hi,hc] using e
theorem background_velocity (n : Bool) (y : I → ℝ) :
    vel n y=v n y*shape (g n y) := by
  let F := coefficients n y
  obtain ⟨hm,hi,_,_,hv,_⟩ := coeff_values n y
  apply Matrix.ext; intro i j
  have alg : F.velocity i j=const (1/2)*twoSum (fun k => F.inv i k*normal (F.metric k j)) := by
    apply Subtype.ext; funext p
    have calc2 (x : I → ℂ) : tr2 x/2=(1/2)*(x 0+x 1) := by unfold tr2; ring
    exact calc2 (fun k => (prescribed n y).inv i k p*radialD ((prescribed n y).metric k j) p)
  have e := congrArg ev alg
  dsimp only [F] at e
  change (bg n y).velocity i j= ∑ k, (bg n y).inv i k*(Curvature.half*dr ((bg n y).metric k j))
  simp only [twoSum,map_add,map_mul,ev_normal,show ev (const (1/2))=Curvature.half from rfl,hm,hi,hv] at e
  rw [e,Fin.sum_univ_two]; ring

theorem gauge (n : Bool) (y : I → ℝ) :
    let u := U n y
    u .v*u .z=1 ∧ (∀ a, da a (u .z)=2*u .z*u (.p a)) ∧ dr (u .z)=u .h*u .z := by
  let F := val n y
  obtain ⟨r,hr,t,ht,gau⟩ := seed_gauge_transport n y
  obtain ⟨r',hr',t',ht',grad⟩ := seed_gradient n y
  have e : ∀ᶠ p : Cylinder in 𝓝 0, F .z p=Complex.exp (2*F .u p) ∧ F .v p=Complex.exp (-(2*F .u p)) :=
    rect hr ht (fun s hs z hz => ⟨(gau s hs z hz).1,(gau s hs z hz).2.1⟩)
  have grad' (a : I) : ∀ᶠ p : Cylinder in 𝓝 0, F (.p a) p=tangD a (F .u) p := by
    have g' : ∀ᶠ p : Cylinder in 𝓝 0, F (.p a) p=Nagumo.D a (fun z => F .u (p.1,z)) p.2 :=
      rect hr' ht' (fun s hs z hz => (grad s hs z hz).2 a)
    filter_upwards [g',(regular n y .u).eventually_analyticAt] with p hp ha
    exact hp.trans (tangent_line a _ p ha).symm
  have pr : Tendsto flat (𝓝 0) (𝓝 0) := by simpa using flat.continuous.tendsto (0:Event)
  refine ⟨?_,fun a => ?_,?_⟩
  · apply Subtype.ext; apply Germ.coe_eq.mpr
    filter_upwards [pr e] with p hp
    change F .v (flat p)*F .z (flat p)=1
    rw [hp.1,hp.2,← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  · obtain ⟨_,eq⟩ := read_tang a _ (regular n y .z)
    rw [← show read _ _=da a (U n y .z) from eq]
    apply Subtype.ext; apply Germ.coe_eq.mpr
    have feq : F .z =ᶠ[𝓝 0] fun p => Complex.exp (2*F .u p) := e.mono fun p h => h.1
    have expEq := feq.eventuallyEq_nhds
    filter_upwards [pr expEq,pr e,pr (grad' a),pr (regular n y .u).eventually_analyticAt] with p he hez hp ha
    let x := flat p
    have f : F .z =ᶠ[𝓝 x] fun q => Complex.exp (2*F .u q) := he
    have ha' : AnalyticAt ℂ (F .u) x := ha
    have hd := ((ha'.differentiableAt.hasFDerivAt.const_mul (2:ℂ)).cexp).fderiv
    change fderiv ℂ (F .z) x ((0:ℂ),Nagumo.axis a)=2*F .z x*F (.p a) x
    rw [f.fderiv_eq,hd,show F (.p a) x=tangD a (F .u) x from hp,show F .z x=_ from hez.1]
    simp [tangD,smul_eq_mul]; ring
  · exact evolved n y .z

theorem metric_split (n : Bool) (y : I → ℝ) :
    let u := U n y
    let s := data n y
    cut (metric s)=u .z • g n y ∧ cut (inverse s)=u .v • v n y := by
  obtain ⟨hm,hi,_,_,_,_⟩ := coeff_values n y
  constructor <;> apply Matrix.ext <;> intro i j
  · change _=U n y .z*(bg n y).metric i j
    rw [← hm]; rfl
  · change _=U n y .v*(bg n y).inv i j
    rw [← hi]; rfl

theorem base_facts (n : Bool) (y : I → ℝ) :
    let G := g n y
    let V := v n y
    G.transpose=G ∧ V.transpose=V ∧ G*V=1 ∧ V*G=1 := by
  obtain ⟨gs,vs,gi,ig⟩ := cut_facts n y
  obtain ⟨q,r⟩ := metric_split n y
  simp only [q,r] at gs vs gi ig
  have rz := (gauge n y).1
  have zr := (mul_comm ..).trans rz
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,rz,zr,one_smul] at gi ig
  rw [Matrix.transpose_smul] at gs vs
  have sm (t z : A) (e : t*z=1) (m : Leaf) (h : z • m.transpose=z • m) : m.transpose=m := by
    have u := congrArg (fun k : Leaf => t • k) h
    simpa only [smul_smul,e,one_smul] using u
  exact ⟨sm _ _ rz _ gs,sm _ _ zr _ vs,gi,ig⟩

theorem base_curvature (n : Bool) (y : I → ℝ) :
    (bg n y).scalar=(v n y*leafRic (gamma n y)).trace := by
  let F := coefficients n y
  obtain ⟨_,hi,hc,hR,_,_⟩ := coeff_values n y
  have alg : F.scalar=twoSum (fun a => twoSum fun b => F.inv a b*twoSum fun k =>
      ang k (F.conn k a b)-ang b (F.conn k a k)+twoSum (fun l =>
        F.conn k k l*F.conn l a b-F.conn k b l*F.conn l a k)) := by
    apply Subtype.ext; funext p; rfl
  have e := congrArg ev alg
  dsimp only [F] at e
  simp only [twoSum,map_add,map_sub,map_mul,hi,hc,hR,ev_ang] at e
  have sym (a b k : I) : (bg n y).conn k a b=(bg n y).conn k b a := by
    change gamma n y a k b=gamma n y b k a
    rw [background_connection]; exact ConformalLeaf.torsion _ _ (base_facts n y).1 a b k
  have vi : (bg n y).inv 1 0=(bg n y).inv 0 1 := congrArg (fun m : Leaf => m 0 1) (base_facts n y).2.1
  rw [e]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,leafRic,Matrix.of_apply,gamma,v,Fin.sum_univ_two,vi,
    sym 1 0 0,sym 1 0 1]
  ring
end Treelabs.CollarBackground
