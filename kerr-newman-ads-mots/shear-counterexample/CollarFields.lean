import RadialGauss
noncomputable section
namespace Treelabs.CollarFields
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.SeedTime Treelabs.SeedCharts
open Treelabs.InitialRestriction Treelabs.CollarProgram Treelabs.Nagumo Treelabs.Cauchy
open Metric Filter
open scoped Topology Matrix BigOperators
set_option maxHeartbeats 2000000
abbrev ax := Treelabs.TimeChart.axis
def flat : Event →L[ℂ] Cylinder := cylinderMap.comp (ContinuousLinearMap.snd ℂ ℂ X)
def pack : Cylinder →L[ℂ] X := ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℂ ℂ Point)
  (fun i => (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ ℂ Point)))
theorem unpack (p : Cylinder) : cylinderMap (pack p)=p := by
  apply Prod.ext
  · rfl
  · funext i; rfl
def val (n : Bool) (y : I → ℝ) (i : Slot) (p : Cylinder) := canonical (prescribed n y) (seedCorner n y) p.1 i p.2
theorem regular (n : Bool) (y : I → ℝ) (i : Slot) : AnalyticAt ℂ (val n y i) 0 := by
  have h : AnalyticAt ℂ (slice n y i) (pack 0) := by simpa using joint_collar n y i
  exact h.comp (pack.analyticAt 0)
def read (f : JField) (h : AnalyticAt ℂ f 0) : A := ofFun (f ∘ flat)
  ((show AnalyticAt ℂ f (flat 0) by simpa using h).comp (flat.analyticAt 0))
theorem read_congr {f g : JField} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (e : f =ᶠ[𝓝 0] g) :
    read f hf=read g hg := (eq_iff _ _ _ _).mpr (e.comp_tendsto (by simpa using flat.continuous.tendsto (0:Event)))
def U (n : Bool) (y : I → ℝ) (i : Slot) := read _ (regular n y i)
theorem U_eq (n : Bool) (y : I → ℝ) (i : Slot) : U n y i=lift (slice n y i) (joint_collar n y i) := rfl
abbrev dr := d (sp 0)
abbrev da (i : I) := d (sp i.succ)
def dir (j : Fin 3) := cylinderMap (ax j)
private theorem delta (j : Fin 3) : flat (sp j)=dir j := rfl
theorem dir_zero : dir 0=((1:ℂ),(0:Point)) := by
  apply Prod.ext
  · rfl
  · funext i; fin_cases i <;> rfl
theorem dir_succ (i : I) : dir i.succ=((0:ℂ),axis i) := by
  apply Prod.ext; · fin_cases i <;> rfl
  · funext j; fin_cases i <;> fin_cases j <;> rfl
theorem read_deriv (j : Fin 3) (f : JField) (hf : AnalyticAt ℂ f 0) :
    d (sp j) (read f hf)=read (diff (dir j) f) (analytic_diff _ hf) := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  have ht : Tendsto flat (𝓝 0) (𝓝 0) := by simpa using flat.continuous.tendsto (0:Event)
  filter_upwards [ht hf.eventually_analyticAt] with p hp
  have e := (hp.differentiableAt.hasFDerivAt.comp p flat.hasFDerivAt).fderiv
  change fderiv ℂ (f ∘ flat) p (sp j)=fderiv ℂ f (flat p) (dir j)
  rw [e]; rfl
theorem read_tang (i : I) (f : JField) (hf : AnalyticAt ℂ f 0) :
    ∃ h : AnalyticAt ℂ (tangD i f) 0, read _ h=da i (read f hf) := by
  have eq : diff (dir i.succ) f=tangD i f := by rw [dir_succ]; rfl
  have h := read_deriv i.succ f hf
  have hr := eq ▸ analytic_diff _ hf
  exact ⟨hr,((read_congr _ hr (EventuallyEq.of_eq eq)).symm.trans h.symm)⟩
theorem read_rad (f : JField) (hf : AnalyticAt ℂ f 0) :
    ∃ h : AnalyticAt ℂ (radialD f) 0, read _ h=dr (read f hf) := by
  have eq : diff (dir 0) f=radialD f := by rw [dir_zero]; rfl
  have h := read_deriv 0 f hf
  have hr := eq ▸ analytic_diff _ hf
  exact ⟨hr,((read_congr _ hr (EventuallyEq.of_eq eq)).symm.trans h.symm)⟩
theorem tangent_line (i : I) (f : JField) (p : Cylinder) (hf : AnalyticAt ℂ f p) :
    tangD i f p=D i (fun z => f (p.1,z)) p.2 := by
  have h : HasFDerivAt (fun z : Point => (p.1,z)) (ContinuousLinearMap.inr ℂ ℂ Point) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (congrArg (fun L : Point →L[ℂ] ℂ => L (axis i)) (hf.differentiableAt.hasFDerivAt.comp p.2 h).fderiv).symm
theorem radial_line (f : JField) (p : Cylinder) (hf : AnalyticAt ℂ f p) :
    HasDerivAt (fun s => f (s,p.2)) (radialD f p) p.1 := by
  have h := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 h

theorem rect {P : Cylinder → Prop} {r t : ℝ} (hr : 0<r) (ht : 0<t)
    (h : ∀ s : ℂ, ‖s‖<t → ∀ z : Point, ‖z‖<r → P (s,z)) : ∀ᶠ p in 𝓝 0, P p := by
  have f : Tendsto (Prod.fst : Cylinder → ℂ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have g : Tendsto (Prod.snd : Cylinder → Point) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [f (ball_mem_nhds _ ht),g (ball_mem_nhds _ hr)] with p hp hq
  exact h p.1 (by simpa using hp) p.2 (by simpa using hq)
def raw (n : Bool) (y : I → ℝ) (e : Expr) (p : Cylinder) :=
  lookup id (canonical (prescribed n y) (seedCorner n y) p.1) p.1 e p.2
def coef (f : JField) : A := by classical exact if h : AnalyticAt ℂ f 0 then read f h else 0
theorem coef_eq (f : JField) (h : AnalyticAt ℂ f 0) : coef f=read f h := by simp [coef,h]
def evaluate (u : Slot → A) : Expr → A
  | .known f => coef f
  | .var i => u i
  | .neg a => -evaluate u a
  | .add a b => evaluate u a+evaluate u b
  | .mul a b => evaluate u a*evaluate u b
  | .dx i a => da i (evaluate u a)
theorem interp (n : Bool) (y : I → ℝ) (e : Expr) (h : Valid e) :
    ∃ hf : AnalyticAt ℂ (raw n y e) 0, read _ hf=evaluate (U n y) e := by
  classical
  induction e with
  | known f =>
    have ha := h f (by simp [leaves]); exact ⟨ha,(coef_eq f ha).symm⟩
  | var i => exact ⟨regular n y i,rfl⟩
  | neg a ih =>
    obtain ⟨ha,eq⟩ := ih h
    exact ⟨ha.neg,congrArg Neg.neg eq⟩
  | add a b ia ib =>
    obtain ⟨ha,ea⟩ := ia (fun f hf => h f (Finset.mem_union_left _ hf))
    obtain ⟨hb,eb⟩ := ib (fun f hf => h f (Finset.mem_union_right _ hf))
    exact ⟨ha.add hb,congrArg₂ (·+·) ea eb⟩
  | mul a b ia ib =>
    obtain ⟨ha,ea⟩ := ia (fun f hf => h f (Finset.mem_union_left _ hf))
    obtain ⟨hb,eb⟩ := ib (fun f hf => h f (Finset.mem_union_right _ hf))
    exact ⟨ha.mul hb,congrArg₂ (·*·) ea eb⟩
  | dx i a ih =>
    obtain ⟨ha,ea⟩ := ih h
    obtain ⟨hr,er⟩ := read_tang i _ ha
    have eq : tangD i (raw n y a) =ᶠ[𝓝 0] raw n y (.dx i a) :=
      ha.eventually_analyticAt.mono fun p hp => tangent_line i _ p hp
    exact ⟨hr.congr eq,((read_congr hr (hr.congr eq) eq).symm.trans er).trans (congrArg (da i) ea)⟩
theorem evolved (n : Bool) (y : I → ℝ) (i : Slot) :
    dr (U n y i)=evaluate (U n y) (rhs (prescribed n y) i) := by
  obtain ⟨r,hr,t,ht,u,hu,_,he⟩ := seed_chart_collar n y
  subst u
  obtain ⟨hR,eR⟩ := read_rad _ (regular n y i)
  obtain ⟨ha,ea⟩ := interp n y _ (prescribed_rhs_analytic _ (prescribed_data_analytic n y).1 i)
  apply (eR.symm.trans _).trans ea
  apply read_congr
  filter_upwards [(regular n y i).eventually_analyticAt,rect (P := fun p => HasDerivAt (fun s => val n y i (s,p.2)) (raw n y (rhs (prescribed n y) i) p) p.1) hr ht (fun s hs z hz => he s hs i z hz)]
    with p hp h
  exact (radial_line _ p hp).unique h
def number (c : ℝ) := coef (fun _ => (c:ℂ))
theorem number_eq (c : ℝ) : number c=scalar c := coef_eq _ analyticAt_const
def operation (n : Bool) (y : I → ℝ) : Ops A := ⟨U n y,number,da⟩
def coeffs (bg : Background) : Coeffs A where
  metric a b := coef (bg.metric a b)
  inv a b := coef (bg.inv a b)
  scalar := coef bg.scalar
  conn a b c := coef (bg.conn a b c)
  velocity a b := coef (bg.velocity a b)
  tangential a b := coef (bg.tangential a b)
  cosmological := bg.cosmological
theorem collar_equations (n : Bool) (y : I → ℝ) (i : Slot) :
    dr (U n y i)=System.rhs (operation n y) (coeffs (prescribed n y)) i := by
  rw [evolved]; cases i <;> simp only [System.rhs,System.lapHat,System.divW,System.divT,
    System.gamma,System.mixedT,System.mixedA,System.wNorm,System.pairTrace,System.baseT,System.raised,
    System.sum2,System.half,System.delta,sub_eq_add_neg] <;> rfl
end Treelabs.CollarFields
