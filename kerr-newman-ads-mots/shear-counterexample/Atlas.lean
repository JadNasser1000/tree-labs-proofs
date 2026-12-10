import PlaneField
import RealChart
noncomputable section
namespace Treelabs.Atlas
open Treelabs.AnalyticGerms Treelabs.Curvature Treelabs.SeedSignature Treelabs.SeedGeometry
open Treelabs.SeedCharts Treelabs.RealTime Treelabs.EvolutionProgram Treelabs.TimeEvolution
open Treelabs.PlaneField Filter
open Treelabs.RealChart (R Mat rc partialR axisR valuesReal)
open scoped Topology Matrix BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-! Pointwise field equations for the single development carried by each
stereographic chart, on an open subset of four real coordinates. -/
abbrev Fn := RealEvent → ℂ
abbrev FMat := Matrix Index Index Fn
/-- Coordinate partial derivative of a function on ℝ × ℝ³. -/
def pd (i : Index) (f : Fn) : Fn := fun p => fderiv ℝ f p (axisR i)
/-- The germ of a function at a point, read in coordinates centered there. -/
def germ (c : RealEvent) : Fn →+* R where
  toFun f := ((fun q => f (c+q) : RealEvent → ℂ) : R)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
theorem germ_pd (c : RealEvent) (i : Index) (f : Fn) : germ c (pd i f)=partialR i (germ c f) := by
  change ((fun q => fderiv ℝ f (c+q) (axisR i) : RealEvent → ℂ) : R)=
    ((fun p => fderiv ℝ (fun q => f (c+q)) p (axisR i) : RealEvent → ℂ) : R)
  congr 1; funext q
  exact congrArg (fun L : RealEvent →L[ℝ] ℂ => L (axisR i))
    (fderiv_comp_add_left (𝕜 := ℝ) (f := f) (x := q) c).symm
theorem shift_ev (c : RealEvent) (P : RealEvent → Prop) (h : ∀ᶠ q in 𝓝 (0:RealEvent), P (c+q)) :
    ∀ᶠ p in 𝓝 c, P p := by
  have t : Tendsto (fun p : RealEvent => p-c) (𝓝 c) (𝓝 0) := by
    have e := (continuous_sub_right c).tendsto c
    rw [sub_self] at e; exact e
  filter_upwards [t.eventually h] with p hp
  simpa using hp
theorem germ_ev (c : RealEvent) (f g : Fn) (h : germ c f=germ c g) : ∀ᶠ p in 𝓝 c, f p=g p :=
  shift_ev c (fun p => f p=g p) (Germ.coe_eq.mp h)
def kc (c : ℂ) : Fn := fun _ => c
theorem germ_kc (c0 : RealEvent) (c : ℂ) : germ c0 (kc c)=rc c := rfl
def lcF (g v : FMat) (j : Index) : FMat := Matrix.of fun i k =>
  ∑ a, v i a*(kc (1/2)*(pd j (g a k)+pd k (g a j)-pd a (g j k)))
def curvF (C : Index → FMat) (a b : Index) : FMat :=
  (Matrix.of fun i j => pd a (C b i j)-pd b (C a i j))+C a*C b-C b*C a
def ricciF (g v : FMat) (i j : Index) : Fn := ∑ u, ∑ a, v u a*(g*curvF (lcF g v) a j) u i
def pairF (v F : FMat) (i j : Index) : Fn := ∑ a, ∑ b, v a b*F i a*F j b
def stressF (g v F : FMat) (i j : Index) : Fn :=
  2*pairF v F i j-kc (1/2)*g i j*(∑ a, ∑ b, v a b*pairF v F a b)
theorem germ_lc (c : RealEvent) (g v : FMat) (j : Index) :
    (lcF g v j).map (germ c)=RealChart.lc (g.map (germ c)) (v.map (germ c)) j := by
  apply Matrix.ext; intro i k
  simp only [lcF,RealChart.lc,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul,map_add,map_sub,germ_pd,germ_kc]
theorem germ_curv (c : RealEvent) (C : Index → FMat) (a b : Index) :
    (curvF C a b).map (germ c)=RealChart.curv (fun i => (C i).map (germ c)) a b := by
  apply Matrix.ext; intro i j
  simp only [curvF,RealChart.curv,Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply,
    Matrix.mul_apply,map_add,map_sub,map_sum,map_mul,germ_pd]
theorem germ_ricci (c : RealEvent) (g v : FMat) (i j : Index) :
    germ c (ricciF g v i j)=RealChart.ricci (g.map (germ c)) (v.map (germ c)) i j := by
  have hc (a b : Index) : RealChart.curv (RealChart.lc (g.map (germ c)) (v.map (germ c))) a b=
      (curvF (lcF g v) a b).map (germ c) := by
    rw [germ_curv]; congr 1; funext k; exact (germ_lc c g v k).symm
  simp only [ricciF,RealChart.ricci,hc,map_sum,map_mul,Matrix.mul_apply,Matrix.map_apply]
theorem germ_pair (c : RealEvent) (v F : FMat) (i j : Index) :
    germ c (pairF v F i j)=RealChart.pairR (v.map (germ c)) (F.map (germ c)) i j := by
  simp only [pairF,RealChart.pairR,map_sum,map_mul,Matrix.map_apply]
theorem germ_stress (c : RealEvent) (g v F : FMat) (i j : Index) :
    germ c (stressF g v F i j)=
      RealChart.stress (g.map (germ c)) (v.map (germ c)) (F.map (germ c)) i j := by
  simp only [stressF,RealChart.stress,map_sub,map_mul,map_sum,germ_pair,germ_kc,Matrix.map_apply,map_ofNat]

/-! ### The four-dimensional tensors of a state over any commutative ring -/
section
variable {α β : Type} [CommRing α] [CommRing β]
def metric4 (u : Slot → α) : Matrix Index Index α :=
  Matrix.of (Fin.cases (Fin.cases (-1) (fun _ => 0)) (fun i => Fin.cases 0 (fun j => u (.metric i j))))
def inverse4 (u : Slot → α) : Matrix Index Index α :=
  Matrix.of (Fin.cases (Fin.cases (-1) (fun _ => 0)) (fun i => Fin.cases 0 (fun j => u (.inv i j))))
def temporal4 (u : Slot → α) (i : Axis) : α :=
  -(u .invVolume*(u (.metric i 0)*u (.electric 0)+u (.metric i 1)*u (.electric 1)+u (.metric i 2)*u (.electric 2)))
def form4 (u : Slot → α) : Matrix Index Index α :=
  Matrix.of (Fin.cases (Fin.cases 0 (temporal4 u)) (fun i => Fin.cases (-(temporal4 u i)) (fun j => u (.magnetic i j))))
theorem metric4_map (f : α →+* β) (u : Slot → α) : (metric4 u).map f=metric4 (fun s => f (u s)) := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · change f (-1)= -1; rw [map_neg,map_one]
  · exact map_zero f
  · exact map_zero f
  · rfl
theorem inverse4_map (f : α →+* β) (u : Slot → α) : (inverse4 u).map f=inverse4 (fun s => f (u s)) := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · change f (-1)= -1; rw [map_neg,map_one]
  · exact map_zero f
  · exact map_zero f
  · rfl
theorem temporal4_map (f : α →+* β) (u : Slot → α) (i : Axis) :
    f (temporal4 u i)=temporal4 (fun s => f (u s)) i := by
  simp only [temporal4,map_neg,map_mul,map_add]
theorem form4_map (f : α →+* β) (u : Slot → α) : (form4 u).map f=form4 (fun s => f (u s)) := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact map_zero f
  · exact temporal4_map f u j
  · change f (-(temporal4 u i))= -(temporal4 (fun s => f (u s)) i); rw [map_neg,temporal4_map]
  · rfl
end
theorem block_metric4 (n : Bool) (y : I → ℝ) : SeedGeometry.block (G n y)=metric4 (state n y) := rfl
theorem block_inverse4 (n : Bool) (y : I → ℝ) : SeedGeometry.block (V n y)=inverse4 (state n y) := rfl
theorem form_form4 (n : Bool) (y : I → ℝ) : SpatialEinstein.form (state n y)=form4 (state n y) := rfl

/-! ### One field on each chart -/
/-- The Gaussian-time development of chart `n`, on all real points. -/
def st (n : Bool) (s : Slot) : Fn := fun p => solution (-3) (SeedTime.initial n 0) s (includeReal p)
/-- The point of the initial two-sphere with stereographic coordinate `y`. -/
def cen (y : I → ℝ) : RealEvent := (0,Fin.cases 0 y)
theorem include_cen (y : I → ℝ) (q : RealEvent) :
    includeReal (cen y+q)=((includeReal q).1,(includeReal q).2+off y) := by
  have c : includeReal (cen y)=(0,off y) := by
    apply Prod.ext
    · simp [includeReal,cen]
    · funext i; refine Fin.cases ?_ (fun a => ?_) i <;> simp [includeReal,cen,liftSpace,off]
  rw [map_add,c]; apply Prod.ext
  · exact zero_add _
  · exact add_comm _ _
theorem st_shift (n : Bool) (y : I → ℝ) (s : Slot) (q : RealEvent) :
    st n s (cen y+q)=solution (-3) (SeedTime.initial n y) s (includeReal q) := by
  change solution (-3) (SeedTime.initial n 0) s (includeReal (cen y+q))=_
  rw [include_cen]; exact (solution_recenter n y s (includeReal q)).symm
theorem slice_ofFun (f : Directions.Scalar) (hf : AnalyticAt ℂ f 0) :
    RealChart.slice (ofFun f hf)=((fun q => f (includeReal q) : RealEvent → ℂ) : R) := rfl
theorem coe_congr (f g : RealEvent → ℂ) (h : ∀ q, f q=g q) : ((f : RealEvent → ℂ) : R)=(g : R) := by
  rw [funext h]
theorem germ_st (n : Bool) (y : I → ℝ) (s : Slot) :
    germ (cen y) (st n s)=RealChart.slice (state n y s) := by
  unfold state; rw [slice_ofFun]
  exact coe_congr _ _ (st_shift n y s)
def gF (n : Bool) : FMat := metric4 (st n)
def vF (n : Bool) : FMat := inverse4 (st n)
def FF (n : Bool) : FMat := form4 (st n)
def volF (n : Bool) : Fn := st n .volume
theorem germ_g (n : Bool) (y : I → ℝ) : (gF n).map (germ (cen y))=RealChart.metric n y := by
  rw [gF,metric4_map,show (fun s => germ (cen y) (st n s))=fun s => RealChart.slice (state n y s) from
    funext (germ_st n y),← metric4_map]; rfl
theorem germ_v (n : Bool) (y : I → ℝ) : (vF n).map (germ (cen y))=RealChart.inv n y := by
  rw [vF,inverse4_map,show (fun s => germ (cen y) (st n s))=fun s => RealChart.slice (state n y s) from
    funext (germ_st n y),← inverse4_map]; rfl
theorem germ_F (n : Bool) (y : I → ℝ) : (FF n).map (germ (cen y))=RealChart.field n y := by
  rw [FF,form4_map,show (fun s => germ (cen y) (st n s))=fun s => RealChart.slice (state n y s) from
    funext (germ_st n y),← form4_map]; rfl
theorem germ_vol (n : Bool) (y : I → ℝ) : germ (cen y) (volF n)=RealChart.volume n y := germ_st n y .volume

/-! ### The field equations at the points of one chart -/
/-- The chart-`n` fields at the real point `p`: mutually inverse real
Lorentzian metric coefficients in Gaussian time, with the Einstein equations
for Λ = −3 and both Maxwell equations. All derivatives are Fréchet
derivatives of the single function `st n`. -/
structure Electrovac (n : Bool) (p : RealEvent) : Prop where
  analytic : ∀ s, AnalyticAt ℝ (st n s) p
  inverse : ∀ i j, (gF n*vF n) i j p=(1 : FMat) i j p
  real : ∀ i j, (gF n i j p).im=0 ∧ (vF n i j p).im=0 ∧ (FF n i j p).im=0
  symmetric : ∀ i j : Axis, (st n (.metric i j) p).re=(st n (.metric j i) p).re
  positive : ∀ w : Space, w≠0 → 0<quad (fun i j => (st n (.metric i j) p).re) w
  einstein : ∀ i j, ricciF (gF n) (vF n) i j p= -3*gF n i j p+stressF (gF n) (vF n) (FF n) i j p
  closed : ∀ a b c, pd a (FF n b c) p+pd b (FF n c a) p+pd c (FF n a b) p=0
  source : ∀ j, (∑ a, pd a ((volF n • (vF n*FF n*(vF n)ᵀ)) a j)) p=0

theorem ev_real (c : RealEvent) (f : Fn) (h : valuesReal (germ c f)) : ∀ᶠ p in 𝓝 c, (f p).im=0 :=
  shift_ev c (fun p => (f p).im=0) h
theorem st_analytic (n : Bool) (y : I → ℝ) (s : Slot) : ∀ᶠ p in 𝓝 (cen y), AnalyticAt ℝ (st n s) p := by
  have h := (joint_time_analytic (-3) _ (SeedTime.initial_analytic n y) s).eventually_analyticAt
  have t : Tendsto includeReal (𝓝 (0:RealEvent)) (𝓝 0) := by
    simpa using includeReal.continuous.tendsto (0:RealEvent)
  apply shift_ev
  filter_upwards [t.eventually h] with q hq
  let f : RealEvent → ℂ := fun q => solution (-3) (SeedTime.initial n y) s (includeReal q)
  have a : AnalyticAt ℝ f q := hq.restrictScalars.comp (includeReal.analyticAt q)
  have e : st n s=fun p => f (p-cen y) := by
    funext p
    have k := st_shift n y s (p-cen y)
    rw [add_sub_cancel] at k; exact k
  rw [e]
  have b : AnalyticAt ℝ (fun p : RealEvent => p-cen y) (cen y+q) := analyticAt_id.sub analyticAt_const
  exact a.comp_of_eq b (add_sub_cancel_left _ _)

/-- Near every point of the initial sphere in chart `n`, the chart's single
field solves the Einstein–Maxwell equations pointwise. -/
theorem chart_points (n : Bool) (y : I → ℝ) : ∀ᶠ p in 𝓝 (cen y), Electrovac n p := by
  have hinv (i j : Index) : germ (cen y) ((gF n*vF n) i j)=germ (cen y) ((1:FMat) i j) := by
    have e : (germ (cen y)).mapMatrix (gF n*vF n)=(germ (cen y)).mapMatrix 1 := by
      rw [map_mul,map_one]; change (gF n).map (germ (cen y))*(vF n).map (germ (cen y))=1
      rw [germ_g,germ_v]; exact RealChart.real_inverse n y
    exact congrFun (congrFun e i) j
  have eg (i j : Index) : germ (cen y) (gF n i j)=RealChart.metric n y i j := congrFun (congrFun (germ_g n y) i) j
  have ev (i j : Index) : germ (cen y) (vF n i j)=RealChart.inv n y i j := congrFun (congrFun (germ_v n y) i) j
  have eF (i j : Index) : germ (cen y) (FF n i j)=RealChart.field n y i j := congrFun (congrFun (germ_F n y) i) j
  have hreal (i j : Index) : ∀ᶠ p in 𝓝 (cen y), (gF n i j p).im=0 ∧ (vF n i j p).im=0 ∧ (FF n i j p).im=0 := by
    obtain ⟨a,b,c⟩ := RealChart.real_components n y i j
    rw [← eg] at a; rw [← ev] at b; rw [← eF] at c
    exact (ev_real _ _ a).and ((ev_real _ _ b).and (ev_real _ _ c))
  have hsig : ∀ᶠ p in 𝓝 (cen y), (∀ i j : Axis, (st n (.metric i j) p).re=(st n (.metric j i) p).re) ∧
      ∀ w : Space, w≠0 → 0<quad (fun i j => (st n (.metric i j) p).re) w := by
    apply shift_ev
    filter_upwards [seed_signature n y] with q hq
    have e : (fun i j => (st n (.metric i j) (cen y+q)).re)=spatial n y q := by
      funext i j; rw [st_shift]; rfl
    constructor
    · intro i j; exact congrFun (congrFun e i) j ▸ congrFun (congrFun e j) i ▸ hq.1 i j
    · rw [e]; exact hq.2
  have hein (i j : Index) : germ (cen y) (ricciF (gF n) (vF n) i j)=
      germ (cen y) (kc (-3)*gF n i j+stressF (gF n) (vF n) (FF n) i j) := by
    rw [germ_ricci,map_add,map_mul,germ_kc,germ_stress,eg,germ_g,germ_v,germ_F]
    exact RealChart.real_einstein n y i j
  have hcl (a b c : Index) : germ (cen y) (pd a (FF n b c)+pd b (FF n c a)+pd c (FF n a b))=germ (cen y) 0 := by
    rw [map_add,map_add,germ_pd,germ_pd,germ_pd,map_zero,eF,eF,eF]
    exact (RealChart.real_maxwell n y).1 a b c
  have den (a j : Index) : germ (cen y) ((volF n • (vF n*FF n*(vF n)ᵀ)) a j)=
      (RealChart.volume n y • (RealChart.inv n y*RealChart.field n y*(RealChart.inv n y)ᵀ)) a j := by
    rw [← germ_v n y,← germ_F n y,← germ_vol n y]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,
      map_mul,map_sum]
  have hso (j : Index) : germ (cen y) (∑ a, pd a ((volF n • (vF n*FF n*(vF n)ᵀ)) a j))=germ (cen y) 0 := by
    rw [map_sum,map_zero]; simp only [germ_pd,den]
    exact (RealChart.real_maxwell n y).2 j
  have A := eventually_all.mpr fun s => st_analytic n y s
  have B := eventually_all.mpr fun i => eventually_all.mpr fun j => germ_ev _ _ _ (hinv i j)
  have C := eventually_all.mpr fun i => eventually_all.mpr fun j => hreal i j
  have D := eventually_all.mpr fun i => eventually_all.mpr fun j => germ_ev _ _ _ (hein i j)
  have E := eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c =>
    germ_ev _ _ _ (hcl a b c)
  have F := eventually_all.mpr fun j => germ_ev _ _ _ (hso j)
  filter_upwards [A,B,C,hsig,D,E,F] with p a b c d e f g
  exact ⟨a,b,c,d.1,d.2,e,f,g⟩

/-! ### The two charts on their overlap -/
/-- Inversion of the stereographic plane at fixed time and radial distance. -/
def invR (p : RealEvent) : RealEvent :=
  (p.1,Fin.cases (p.2 0) (fun a => p.2 a.succ/(p.2 1^2+p.2 2^2)))
/-- Composition with the inversion. -/
def compR : Fn →+* Fn where
  toFun f := fun p => f (invR p)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
/-- The angular position of a real point, as a complex pair. -/
def ang (p : RealEvent) : Nagumo.Point := fun a => ((p.2 a.succ : ℝ) : ℂ)
/-- Spatial Jacobian of the inversion: the identity on the radial coordinate. -/
def hF : Matrix Axis Axis Fn :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0))
    (fun a => Fin.cases 0 (fun i p => SeedCharts.jac (ang p) a i)))
/-- Four-dimensional Jacobian of the inversion: the identity on time. -/
def ΛF : FMat := Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun a => Fin.cases 0 (fun i => hF a i)))
theorem cen_t (y : I → ℝ) : (cen y).1=0 := rfl
theorem cen_0 (y : I → ℝ) : (cen y).2 0=0 := rfl
theorem cen_s (y : I → ℝ) (a : I) : (cen y).2 a.succ=y a := rfl
theorem cen_1 (y : I → ℝ) : (cen y).2 1=y 0 := rfl
theorem cen_2 (y : I → ℝ) : (cen y).2 2=y 1 := rfl
theorem shift_ang (y : I → ℝ) (q : RealEvent) :
    BackgroundOverlap.shiftX y (includeReal q).2=ang (cen y+q) := by
  funext a
  simp [BackgroundOverlap.shiftX,SeedCharts.shift,embed,SeedTime.angularMap,includeReal,liftSpace,ang,cen_s]
theorem trans_real (y : I → ℝ) (q : RealEvent) :
    InversionGerm.transitionF y (includeReal q)=
      ((includeReal (invR (cen y+q))).1,
        (includeReal (invR (cen y+q))).2-off (InversionGerm.opposite y)) := by
  apply Prod.ext
  · simp [InversionGerm.transitionF,includeReal,invR,cen_t]
  · funext i; refine Fin.cases ?_ (fun a => ?_) i
    · simp [InversionGerm.transitionF,CollarFields.pack,includeReal,liftSpace,invR,cen_0,off]
    · have e : ((InversionGerm.opposite y a : ℝ) : ℂ)=invert (embed y) a :=
        congrFun (InversionGerm.opp_embed y) a
      simp [InversionGerm.transitionF,CollarFields.pack,InversionGerm.angle,SeedTime.angularMap,
        includeReal,liftSpace,invR,cen_s,cen_1,cen_2,off,e,invert,embed,t]
theorem slice_pull (y : I → ℝ) (hu : t (embed y)≠0) (f : Directions.Scalar) (hf : AnalyticAt ℂ f 0) :
    RealChart.slice ((InversionGerm.transition y hu).pull (ofFun f hf))=
      ((fun q => f (InversionGerm.transitionF y (includeReal q)) : RealEvent → ℂ) : R) := rfl
theorem slice_lift (f : SeedTime.X → ℂ) (hf : AnalyticAt ℂ f 0) :
    RealChart.slice (InitialRestriction.lift f hf)=((fun q => f (includeReal q).2 : RealEvent → ℂ) : R) := rfl
theorem germ_fun (c : RealEvent) (f : Fn) : germ c f=((fun q => f (c+q) : RealEvent → ℂ) : R) := rfl
/-- The opposite chart's development, pulled back by the complex transition
germ and restricted to real points, is its real field composed with the inversion. -/
theorem slice_state_pull (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) (s : Slot) :
    RealChart.slice (SeedTransition.m y hu (state (!n) (InversionGerm.opposite y) s))=
      germ (cen y) (compR (st (!n) s)) := by
  unfold state; rw [slice_pull,germ_fun]
  apply coe_congr; intro q
  rw [trans_real,solution_recenter (!n) (InversionGerm.opposite y) s]
  dsimp only; rw [sub_add_cancel]; rfl
theorem slice_J (y : I → ℝ) (hu : t (embed y)≠0) (a i : I) :
    RealChart.slice (BackgroundOverlap.J y hu a i)=germ (cen y) (fun p => SeedCharts.jac (ang p) a i) := by
  change RealChart.slice (InitialRestriction.lift _ (BackgroundOverlap.jac_an y hu a i))=_
  rw [slice_lift,germ_fun]
  apply coe_congr; intro q
  rw [shift_ang]
theorem slice_H (y : I → ℝ) (hu : t (embed y)≠0) (a i : Axis) :
    RealChart.slice (TimeCandidate.H y hu a i)=germ (cen y) (hF a i) := by
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun i => ?_) i
  · exact (map_one _).trans (map_one _).symm
  · exact (map_zero _).trans (map_zero _).symm
  · exact (map_zero _).trans (map_zero _).symm
  · exact slice_J y hu a i
theorem compR_apply (f : Fn) (p : RealEvent) : compR f p=f (invR p) := rfl
section
variable (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0)
/-- Covariant transformation of a block of spatial two-tensor slots. -/
theorem cov_germ (k : Axis → Axis → Slot)
    (h : ∀ i j, TimeInitial.cand n y hu (k i j)=
      ((TimeCandidate.H y hu)ᵀ*(Matrix.of fun a b => state (!n) (InversionGerm.opposite y) (k a b)).map
        (SeedTransition.m y hu)*TimeCandidate.H y hu) i j) (i j : Axis) :
    germ (cen y) (st n (k i j))=germ (cen y) (∑ a, ∑ b, hF a i*compR (st (!n) (k a b))*hF b j) := by
  rw [germ_st,← TimeInitial.time_agreement n y hu,h]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul,
    slice_H,slice_state_pull,Finset.sum_mul]
  exact Finset.sum_comm
include hu in
theorem temporal_germ (i : Axis) :
    germ (cen y) (temporal4 (st n) i)=germ (cen y) (∑ a, hF a i*compR (temporal4 (st (!n)) a)) := by
  have e : TimeForms.f0 (TimeInitial.cand n y hu) i=
      ((TimeCandidate.H y hu)ᵀ *ᵥ fun c => SeedTransition.m y hu
        (TimeForms.f0 (state (!n) (InversionGerm.opposite y)) c)) i :=
    congrFun (TimeEquations.f0_t (TimeSeed.frame n y hu)) i
  rw [TimeInitial.time_agreement] at e
  have l : germ (cen y) (temporal4 (st n) i)=RealChart.slice (TimeForms.f0 (state n y) i) := by
    rw [temporal4_map,show (fun s => germ (cen y) (st n s))=fun s => RealChart.slice (state n y s) from
      funext (germ_st n y),← temporal4_map]; rfl
  rw [l,e]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,map_sum,map_mul,slice_H]
  refine Finset.sum_congr rfl fun a _ => ?_
  have r : germ (cen y) (compR (temporal4 (st (!n)) a))=
      temporal4 (fun s => germ (cen y) (compR (st (!n) s))) a := by
    rw [temporal4_map compR,temporal4_map (germ (cen y))]
  have q : RealChart.slice (SeedTransition.m y hu (temporal4 (state (!n) (InversionGerm.opposite y)) a))=
      temporal4 (fun s => RealChart.slice (SeedTransition.m y hu (state (!n) (InversionGerm.opposite y) s))) a := by
    rw [temporal4_map (SeedTransition.m y hu),temporal4_map RealChart.slice]
  rw [r,← funext (slice_state_pull n y hu)]
  exact congrArg _ q
end

/-- The fields of chart `n` at `p` are the tensor pullbacks, by the inversion,
of the fields of the opposite chart at the image point. -/
structure Glued (n : Bool) (p : RealEvent) : Prop where
  metric : ∀ i j, gF n i j p=∑ a, ∑ b, ΛF a i p*gF (!n) a b (invR p)*ΛF b j p
  field : ∀ i j, FF n i j p=∑ a, ∑ b, ΛF a i p*FF (!n) a b (invR p)*ΛF b j p
theorem L00 : ΛF 0 0=1 := rfl
theorem L0s (i : Axis) : ΛF 0 i.succ=0 := rfl
theorem Ls0 (a : Axis) : ΛF a.succ 0=0 := rfl
theorem Lss (a i : Axis) : ΛF a.succ i.succ=hF a i := rfl
theorem g00 (n : Bool) : gF n 0 0= -1 := rfl
theorem g0s (n : Bool) (j : Axis) : gF n 0 j.succ=0 := rfl
theorem gs0 (n : Bool) (i : Axis) : gF n i.succ 0=0 := rfl
theorem gss (n : Bool) (i j : Axis) : gF n i.succ j.succ=st n (.metric i j) := rfl
theorem F00 (n : Bool) : FF n 0 0=0 := rfl
theorem F0s (n : Bool) (j : Axis) : FF n 0 j.succ=temporal4 (st n) j := rfl
theorem Fs0 (n : Bool) (i : Axis) : FF n i.succ 0= -temporal4 (st n) i := rfl
theorem Fss (n : Bool) (i j : Axis) : FF n i.succ j.succ=st n (.magnetic i j) := rfl
theorem glue4 (n : Bool) (p : RealEvent)
    (A : ∀ i j, st n (.metric i j) p=∑ a, ∑ b, hF a i p*st (!n) (.metric a b) (invR p)*hF b j p)
    (B : ∀ i j, st n (.magnetic i j) p=∑ a, ∑ b, hF a i p*st (!n) (.magnetic a b) (invR p)*hF b j p)
    (C : ∀ i, temporal4 (st n) i p=∑ a, hF a i p*temporal4 (st (!n)) a (invR p)) : Glued n p := by
  constructor
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.sum_univ_succ (n := 3),L00,L0s,Ls0,Lss,g00,g0s,gs0,gss,Pi.one_apply,Pi.zero_apply,
        Pi.neg_apply,mul_zero,zero_mul,mul_one,one_mul,Finset.sum_const_zero,add_zero,zero_add]
    · simp only [Fin.sum_univ_succ (n := 3),L00,L0s,Ls0,Lss,g00,g0s,gs0,gss,Pi.one_apply,Pi.zero_apply,
        Pi.neg_apply,mul_zero,zero_mul,mul_one,one_mul,Finset.sum_const_zero,add_zero,zero_add]
    · simp only [Fin.sum_univ_succ (n := 3),L00,L0s,Ls0,Lss,g00,g0s,gs0,gss,Pi.one_apply,Pi.zero_apply,
        Pi.neg_apply,mul_zero,zero_mul,mul_one,one_mul,Finset.sum_const_zero,add_zero,zero_add]
    · simp only [Fin.sum_univ_succ (n := 3),L00,L0s,Ls0,Lss,g00,g0s,gs0,gss,Pi.one_apply,Pi.zero_apply,
        Pi.neg_apply,mul_zero,zero_mul,mul_one,one_mul,Finset.sum_const_zero,add_zero,zero_add]
      exact A i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.sum_univ_succ (n := 3),L00,L0s,Ls0,Lss,F00,F0s,Fs0,Fss,Pi.one_apply,Pi.zero_apply,
        Pi.neg_apply,mul_zero,zero_mul,mul_one,one_mul,Finset.sum_const_zero,add_zero,zero_add]
    · simp only [Fin.sum_univ_succ (n := 3),L00,L0s,Ls0,Lss,F00,F0s,Fs0,Fss,Pi.one_apply,Pi.zero_apply,
        Pi.neg_apply,mul_zero,zero_mul,mul_one,one_mul,Finset.sum_const_zero,add_zero,zero_add]
      rw [C]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · simp only [Fin.sum_univ_succ (n := 3),L00,L0s,Ls0,Lss,F00,F0s,Fs0,Fss,Pi.one_apply,Pi.zero_apply,
        Pi.neg_apply,mul_zero,zero_mul,mul_one,one_mul,Finset.sum_const_zero,add_zero,zero_add]
      rw [C,← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => (mul_neg _ _).symm
    · simp only [Fin.sum_univ_succ (n := 3),L00,L0s,Ls0,Lss,F00,F0s,Fs0,Fss,Pi.one_apply,Pi.zero_apply,
        Pi.neg_apply,mul_zero,zero_mul,mul_one,one_mul,Finset.sum_const_zero,add_zero,zero_add]
      exact B i j

/-- Near every sphere point other than the pole of chart `n`, the two charts
carry the same metric and Maxwell field. -/
theorem glued_points (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) : ∀ᶠ p in 𝓝 (cen y), Glued n p := by
  have A := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    germ_ev _ _ _ (cov_germ n y hu .metric (fun _ _ => rfl) i j)
  have B := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    germ_ev _ _ _ (cov_germ n y hu .magnetic (fun _ _ => rfl) i j)
  have C := eventually_all.mpr fun i => germ_ev _ _ _ (temporal_germ n y hu i)
  filter_upwards [A,B,C] with p a b c
  refine glue4 n p (fun i j => ?_) (fun i j => ?_) (fun i => ?_)
  · have e := a i j
    simpa only [Finset.sum_apply,Pi.mul_apply,compR_apply] using e
  · have e := b i j
    simpa only [Finset.sum_apply,Pi.mul_apply,compR_apply] using e
  · have e := c i
    simpa only [Finset.sum_apply,Pi.mul_apply,compR_apply] using e

/-! ### One neighborhood of the whole sphere -/
/-- The coordinate box of either chart: small proper time and radial distance,
stereographic radius below 3. The initial sphere is `{p.1 = 0, p.2 0 = 0}`. -/
def InChart (ε : ℝ) (p : RealEvent) : Prop := |p.1|<ε ∧ |p.2 0|<ε ∧ p.2 1^2+p.2 2^2<9
def disc : Set (I → ℝ) := {y | y 0^2+y 1^2 ≤ 9}
def annulus : Set (I → ℝ) := {y | 1/9 ≤ y 0^2+y 1^2 ∧ y 0^2+y 1^2 ≤ 9}
theorem disc_compact : IsCompact disc := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (by fun_prop) continuous_const
  · apply (Metric.isBounded_closedBall (x := (0 : I → ℝ)) (r := 3)).subset
    intro y hy
    have h : y 0^2+y 1^2 ≤ 9 := hy
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro a; rw [Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ (by norm_num)
    fin_cases a
    · change y 0^2 ≤ 3^2; nlinarith [sq_nonneg (y 1)]
    · change y 1^2 ≤ 3^2; nlinarith [sq_nonneg (y 0)]
theorem annulus_compact : IsCompact annulus := by
  have c : Continuous fun y : I → ℝ => y 0^2+y 1^2 := by fun_prop
  have k : IsClosed ({y : I → ℝ | 1/9 ≤ y 0^2+y 1^2} ∩ {y : I → ℝ | y 0^2+y 1^2 ≤ 9}) :=
    (isClosed_le continuous_const c).inter (isClosed_le c continuous_const)
  exact disc_compact.of_isClosed_subset k (fun _ h => h.2)
theorem cen_continuous : Continuous cen := by
  refine continuous_const.prodMk (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun a => ?_) i
  · exact continuous_const
  · exact continuous_apply a
/-- A property holding near every sphere point with stereographic coordinate
in a compact set holds on a uniform coordinate slab. -/
theorem uniform (P : RealEvent → Prop) (K : Set (I → ℝ)) (hK : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ p in 𝓝 (cen y), P p) :
    ∃ ε>0, ∀ p : RealEvent, |p.1|<ε → |p.2 0|<ε → (fun a => p.2 a.succ) ∈ K → P p := by
  have sub : cen '' K ⊆ {p | ∀ᶠ q in 𝓝 p, P q} := by
    rintro _ ⟨y,hy,rfl⟩; exact h y hy
  obtain ⟨ε,hε,H⟩ := (hK.image cen_continuous).exists_thickening_subset_open
    isOpen_setOfPred_eventually_nhds sub
  refine ⟨ε,hε,fun p ht hr hz => ?_⟩
  have m : p ∈ Metric.thickening ε (cen '' K) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨_,⟨_,hz,rfl⟩,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    constructor
    · rw [Real.dist_eq]; simpa [cen] using ht
    · rw [dist_pi_lt_iff hε]; intro b
      refine Fin.cases ?_ (fun a => ?_) b
      · rw [Real.dist_eq]; simpa [cen] using hr
      · rw [Real.dist_eq]; simpa [cen] using hε
  exact (H m).self_of_nhds
theorem invR_t (p : RealEvent) : (invR p).1=p.1 := rfl
theorem invR_0 (p : RealEvent) : (invR p).2 0=p.2 0 := rfl
theorem invR_1 (p : RealEvent) : (invR p).2 1=p.2 1/(p.2 1^2+p.2 2^2) := rfl
theorem invR_2 (p : RealEvent) : (invR p).2 2=p.2 2/(p.2 1^2+p.2 2^2) := rfl
theorem invR_box (ε : ℝ) (p : RealEvent) (h : InChart ε p) (hp : 1/9<p.2 1^2+p.2 2^2) :
    InChart ε (invR p) := by
  refine ⟨h.1,h.2.1,?_⟩
  rw [invR_1,invR_2]
  have pos : 0<p.2 1^2+p.2 2^2 := lt_trans (by norm_num) hp
  have e : (p.2 1/(p.2 1^2+p.2 2^2))^2+(p.2 2/(p.2 1^2+p.2 2^2))^2=1/(p.2 1^2+p.2 2^2) := by
    field_simp
  rw [e,div_lt_iff₀ pos]; linarith
theorem regular_of_radius (y : I → ℝ) (h : 0<y 0^2+y 1^2) : t (embed y)≠0 := by
  have e : t (embed y)=((y 0^2+y 1^2 : ℝ) : ℂ) := by simp [t,embed]
  rw [e]; exact Complex.ofReal_ne_zero.mpr h.ne'

/-- **One spacetime containing the whole sphere.** There is a uniform ε > 0
such that each of the two stereographic charts carries, on its whole
coordinate box, real analytic fields solving the Einstein–Maxwell equations
with Λ = −3, and on the overlap `1/9 < |z|² < 9` the inversion maps box to box
and identifies the metric and the Maxwell field of the two charts as tensors.
The boxes glued along the inversion contain the entire initial sphere
`{t = 0, r = 0}`: chart `n` contains the points `|z| < 3` including its pole
`z = 0`, and the complement lies in the opposite chart. -/
theorem two_chart_spacetime : ∃ ε>0,
    (∀ n p, InChart ε p → Electrovac n p) ∧
    (∀ n p, InChart ε p → 1/9<p.2 1^2+p.2 2^2 → InChart ε (invR p) ∧ Glued n p) := by
  obtain ⟨a,ha,A⟩ := uniform (fun p => ∀ n, Electrovac n p) disc disc_compact
    (fun y _ => eventually_all.mpr fun n => chart_points n y)
  obtain ⟨b,hb,B⟩ := uniform (fun p => ∀ n, Glued n p) annulus annulus_compact
    (fun y hy => eventually_all.mpr fun n =>
      glued_points n y (regular_of_radius y (lt_of_lt_of_le (by norm_num) hy.1)))
  refine ⟨min a b,lt_min ha hb,fun n p hp => ?_,fun n p hp hz => ⟨invR_box _ p hp hz,?_⟩⟩
  · exact A p (lt_of_lt_of_le hp.1 (min_le_left _ _)) (lt_of_lt_of_le hp.2.1 (min_le_left _ _))
      (show p.2 1^2+p.2 2^2 ≤ 9 from hp.2.2.le) n
  · exact B p (lt_of_lt_of_le hp.1 (min_le_right _ _)) (lt_of_lt_of_le hp.2.1 (min_le_right _ _))
      (show 1/9 ≤ p.2 1^2+p.2 2^2 ∧ p.2 1^2+p.2 2^2 ≤ 9 from ⟨hz.le,hp.2.2.le⟩) n

/-! ### The inversion is the coordinate change between the charts -/
theorem invR_invR (p : RealEvent) (hp : p.2 1^2+p.2 2^2≠0) : invR (invR p)=p := by
  have e : (p.2 1/(p.2 1^2+p.2 2^2))^2+(p.2 2/(p.2 1^2+p.2 2^2))^2=1/(p.2 1^2+p.2 2^2) := by
    field_simp
  apply Prod.ext
  · rfl
  · funext i; refine Fin.cases ?_ (fun a => ?_) i
    · rfl
    · change p.2 a.succ/(p.2 1^2+p.2 2^2)/((invR p).2 1^2+(invR p).2 2^2)=p.2 a.succ
      rw [invR_1,invR_2,e]; field_simp
theorem invR_cen (y : I → ℝ) : invR (cen y)=cen (InversionGerm.opposite y) := by
  apply Prod.ext
  · rfl
  · funext i; refine Fin.cases ?_ (fun a => ?_) i <;> rfl
theorem cen_box (ε : ℝ) (hε : 0<ε) (y : I → ℝ) (h : y 0^2+y 1^2<9) : InChart ε (cen y) := by
  refine ⟨?_,?_,h⟩
  · rw [cen_t,abs_zero]; exact hε
  · rw [cen_0,abs_zero]; exact hε
/-- The four real coordinates. -/
def coord (a : Index) : RealEvent →L[ℝ] ℝ :=
  Fin.cases (motive := fun _ => RealEvent →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ Space)
    (fun k => (ContinuousLinearMap.proj k : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Space)) a
theorem coord_axis (a i : Index) : coord a (axisR i)=if a=i then 1 else 0 := by
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun i => ?_) i
  · simp [coord,axisR]
  · simp [coord,axisR,(Fin.succ_ne_zero i).symm]
  · simp [coord,axisR,Fin.succ_ne_zero]
  · simp [coord,axisR,Pi.single_apply]
theorem hF_ss (b k : I) (p : RealEvent) : hF b.succ k.succ p=SeedCharts.jac (ang p) b k := rfl
theorem ifp {α : Type} (p : Prop) [Decidable p] (h : p) (a b : α) : (if p then a else b)=a := by
  simp [h]
theorem coord2 (p : RealEvent) : coord 2 p=p.2 1 := rfl
theorem coord3 (p : RealEvent) : coord 3 p=p.2 2 := rfl
theorem radius_fderiv (p : RealEvent) :
    HasFDerivAt (fun q : RealEvent => coord 2 q^2+coord 3 q^2)
      ((2*coord 2 p) • coord 2+(2*coord 3 p) • coord 3) p := by
  have h2 := ((coord 2).hasFDerivAt (x := p)).pow 2
  have h3 := ((coord 3).hasFDerivAt (x := p)).pow 2
  have e : ((2*coord 2 p) • coord 2+(2*coord 3 p) • coord 3 : RealEvent →L[ℝ] ℝ)=
      (2 • coord 2 p^(2-1)) • coord 2+(2 • coord 3 p^(2-1)) • coord 3 := by norm_num
  rw [e]; exact h2.add h3
/-- `ΛF` is the Jacobian matrix of the inversion in the four real coordinates. -/
theorem invR_jacobian (p : RealEvent) (hp : p.2 1^2+p.2 2^2≠0) (a i : Index) :
    ((fderiv ℝ (fun q => coord a (invR q)) p (axisR i) : ℝ) : ℂ)=ΛF a i p := by
  refine Fin.cases ?_ (fun a => ?_) a
  · have e : (fun q => coord 0 (invR q))=coord 0 := rfl
    rw [e,ContinuousLinearMap.fderiv,coord_axis]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [L00]
    · simp [L0s,(Fin.succ_ne_zero i).symm]
  · refine Fin.cases ?_ (fun b => ?_) a
    · have e : (fun q => coord (Fin.succ 0) (invR q))=coord (Fin.succ 0) := rfl
      rw [e,ContinuousLinearMap.fderiv,coord_axis]
      refine Fin.cases ?_ (fun i => ?_) i
      · have z : ΛF (Fin.succ 0) 0 p=0 := rfl
        rw [z,TimeInitial.ifn _ (Fin.succ_ne_zero _)]; exact Complex.ofReal_zero
      · refine Fin.cases ?_ (fun k => ?_) i
        · have z : ΛF (Fin.succ 0) (Fin.succ 0) p=1 := rfl
          rw [z,ifp _ rfl]; exact Complex.ofReal_one
        · have z : ΛF (Fin.succ 0) (Fin.succ (Fin.succ k)) p=0 := rfl
          have ne : Fin.succ (0 : Fin 3)≠Fin.succ (Fin.succ k) :=
            fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h).symm
          rw [z,TimeInitial.ifn _ ne]; exact Complex.ofReal_zero
    · have hu : HasFDerivAt (fun q : RealEvent => coord b.succ.succ q) (coord b.succ.succ) p :=
        (coord b.succ.succ).hasFDerivAt
      have hi := (hasDerivAt_inv hp).comp_hasFDerivAt p (radius_fderiv p)
      have hd := hu.mul hi
      have e : (fun q => coord b.succ.succ (invR q))=
          fun q => coord b.succ.succ q*((fun y : ℝ => y⁻¹) ∘ fun q : RealEvent => coord 2 q^2+coord 3 q^2) q :=
        funext fun q => div_eq_mul_inv _ _
      have hd' : HasFDerivAt (fun q : RealEvent => coord b.succ.succ q*
          ((fun y : ℝ => y⁻¹) ∘ fun q : RealEvent => coord 2 q^2+coord 3 q^2) q) _ p := hd
      rw [e,hd'.fderiv]
      simp only [smul_apply,add_apply,coord_axis,smul_eq_mul,Function.comp_apply,coord2,coord3]
      refine Fin.cases ?_ (fun i => ?_) i
      · have z : ΛF b.succ.succ 0 p=0 := rfl
        simp [z,Fin.succ_ne_zero]
      · refine Fin.cases ?_ (fun k => ?_) i
        · have z : ΛF b.succ.succ 1 p=0 := rfl
          have ne : b.succ.succ≠Fin.succ (0 : Fin 3) := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
          have ne' : b.succ.succ≠(1 : Fin 4) := ne
          simp [z,ne']
        · have z : ΛF b.succ.succ k.succ.succ p=SeedCharts.jac (ang p) b k := rfl
          have hc : ((p.2 1:ℝ):ℂ)^2+((p.2 2:ℝ):ℂ)^2≠0 := by exact_mod_cast hp
          rw [z]
          fin_cases b <;> fin_cases k
          · simp [SeedCharts.jac,ident,ang,t,coord2,coord3]
            field_simp; ring
          · simp [SeedCharts.jac,ident,ang,t,coord2,coord3]
            field_simp
          · simp [SeedCharts.jac,ident,ang,t,coord2,coord3]
            field_simp
          · simp [SeedCharts.jac,ident,ang,t,coord2,coord3]
            field_simp; ring
/-- A sphere point outside the coordinate disc of one chart lies inside the
disc of the opposite chart. -/
theorem sphere_cover (y : I → ℝ) (h : 9 ≤ y 0^2+y 1^2) :
    InversionGerm.opposite y 0^2+InversionGerm.opposite y 1^2<9 := by
  have pos : 0<y 0^2+y 1^2 := by linarith
  have e : InversionGerm.opposite y 0^2+InversionGerm.opposite y 1^2=1/(y 0^2+y 1^2) := by
    simp only [InversionGerm.opposite]; field_simp
  rw [e,div_lt_iff₀ pos]; nlinarith

/-! ### Target statement, not proved in this package -/
/-- Rotation of the stereographic plane by the unit vector `(c,s)`. -/
def rotR (c s : ℝ) (p : RealEvent) : RealEvent :=
  (p.1,Fin.cases (p.2 0) ![c*p.2 1-s*p.2 2,s*p.2 1+c*p.2 2])
/-- Its constant Jacobian in the four coordinates. -/
def RotF (c s : ℝ) : Matrix Index Index ℂ := !![1,0,0,0;0,1,0,0;0,0,c,-s;0,0,s,c]
/-- Rotation covariance of both charts' fields on the coordinate boxes.
This is a definition only. No theorem of this package proves or assumes it. -/
def RotationCovariant (ε : ℝ) : Prop :=
  ∀ c s : ℝ, c^2+s^2=1 → ∀ n p, InChart ε p →
    (∀ i j, gF n i j p=∑ a, ∑ b, RotF c s a i*gF n a b (rotR c s p)*RotF c s b j) ∧
    (∀ i j, FF n i j p=∑ a, ∑ b, RotF c s a i*FF n a b (rotR c s p)*RotF c s b j)
end Treelabs.Atlas
