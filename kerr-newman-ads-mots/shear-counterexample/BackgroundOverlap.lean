import InversionGerm
import CollarTerms
noncomputable section
namespace Treelabs.BackgroundOverlap
open Treelabs.SeedCharts Treelabs.SeedTime Treelabs.Nagumo Treelabs.AnalyticGerms Treelabs.GermPullback
open Treelabs.InversionGerm Treelabs.Directions Treelabs.CollarFields Treelabs.CollarBackground Treelabs.RadialGauss
open Metric Filter
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 1800000
theorem from_reals (f g : X → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ z : X in 𝓝 0, ∀ y : Fin 3 → ℝ, RealIdentity.inc y=z → f z=g z) : f =ᶠ[𝓝 0] g := by
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp ((hf.eventually_analyticAt.and hg.eventually_analyticAt).and he)
  filter_upwards [ball_mem_nhds (0:X) (show 0<r/3 by positivity)] with z hz
  apply RealIdentity.extend f g r hr (fun x hx => (H hx).1.1) (fun x hx => (H hx).1.2) _ z (by simpa using hz)
  intro y hy; exact (H (by simpa using hy)).2 y rfl

def shiftX (y : I → ℝ) (x : X) := shift y (angularMap x)
def step (y : I → ℝ) (x : X) := (transitionF y (0,x)).2
theorem step_zero (y : I → ℝ) : step y 0=0 := congrArg Prod.snd (transition_zero y)
theorem step_an (y : I → ℝ) (h : t (embed y)≠0) : AnalyticAt ℂ (step y) 0 := by
  let inn := ContinuousLinearMap.inr ℂ ℂ X
  have a : AnalyticAt ℂ (transitionF y) (inn 0) := by rw [map_zero]; exact transition_analytic y h
  exact ((ContinuousLinearMap.snd ℂ ℂ X).analyticAt _).comp (a.comp (inn.analyticAt 0))
theorem opp_shift (y : I → ℝ) (x : X) : shiftX (opposite y) (step y x)=invert (shiftX y x) := by
  change embed (opposite y)+(invert (embed y+angularMap x)-invert (embed y))=_
  rw [opp_embed,add_sub_cancel]; rfl
theorem shift_an (y : I → ℝ) : AnalyticAt ℂ (shiftX y) 0 := analyticAt_const.add (angularMap.analyticAt _)
theorem nonzero (y : I → ℝ) (h : t (embed y)≠0) : t (shiftX y 0)≠0 := by simpa [shiftX,shift] using h
theorem jac_an (y : I → ℝ) (h : t (embed y)≠0) (i j : I) :
    AnalyticAt ℂ (fun x => jac (shiftX y x) i j) 0 := by
  have reg := (analytic_t' (shiftX y 0)).comp (shift_an y)
  have comp (i : I) := ((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt _).comp (shift_an y)
  unfold jac; exact (analyticAt_const.div reg (nonzero y h)).sub
    (((analyticAt_const.mul (comp i)).mul (comp j)).div (reg.pow 2) (pow_ne_zero _ (nonzero y h)))
where
  analytic_t' (z : Point) : AnalyticAt ℂ t z :=
    (((ContinuousLinearMap.proj 0 : Point →L[ℂ] ℂ).analyticAt z).pow 2).add
      (((ContinuousLinearMap.proj 1 : Point →L[ℂ] ℂ).analyticAt z).pow 2)
def J (y : I → ℝ) (h : t (embed y)≠0) : Leaf :=
  Matrix.of fun i j => InitialRestriction.lift _ (jac_an y h i j)
def pull (y : I → ℝ) (h : t (embed y)≠0) (a : Leaf) : Leaf :=
  (J y h).transpose*(a.map (transition y h).pull)*(J y h)
private def cmp (n : Bool) (y : I → ℝ) (k : Bool) (i j : I) (x : X) :=
  if k then (prescribed n y).metric i j (cylinderMap x) else (prescribed n y).tangential i j (cylinderMap x)
private theorem reg_cmp (n : Bool) (y : I → ℝ) (k : Bool) (i j : I) : AnalyticAt ℂ (cmp n y k i j) 0 := by
  have hp (f : JField) (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun x => f (cylinderMap x)) 0 := by
    apply AnalyticAt.comp (g := f) (f := cylinderMap) _ (cylinderMap.analyticAt _); simpa using hf
  cases k
  · exact hp _ ((prescribed_data_analytic n y).1.2.2.2.2.2 i j)
  · exact hp _ ((prescribed_data_analytic n y).1.1 i j)
private def Bmat (n : Bool) (y : I → ℝ) (k : Bool) : Leaf :=
  Matrix.of fun i j => InitialRestriction.lift _ (reg_cmp n y k i j)
private theorem Btrue (n : Bool) (y : I → ℝ) : Bmat n y true=CollarBackground.g n y := by
  apply Matrix.ext; intro i j; exact (coeff_values n y).1 i j
private theorem Bfalse (n : Bool) (y : I → ℝ) : Bmat n y false=CollarTerms.T0 n y := by
  apply Matrix.ext; intro i j; exact (coeff_values n y).2.2.2.2.2 i j
private theorem cmp_read (n : Bool) (y : I → ℝ) (k : Bool) (x : X) :
    (fun i j => cmp n y k i j x)=
      if k then freeMetric h (freeVelocity n) (x 0,shiftX y x) else extrinsic n (shiftX y x) := by
  cases k <;> rfl
private theorem common (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) (k : Bool) :
    pull y hu (Bmat (!n) (opposite y) k)=Bmat n y k := by
  apply Matrix.ext; intro i j
  let z := shiftX y
  let F := fun a b x => cmp (!n) (opposite y) k a b (step y x)
  let left := fun x => pullTensor (z x) (fun a b => F a b x) i j
  have ra (a b : I) : AnalyticAt ℂ (F a b) 0 := by
    have h : AnalyticAt ℂ (cmp (!n) (opposite y) k a b) (step y 0) := by rw [step_zero]; exact reg_cmp .. 
    exact h.comp (step_an y hu)
  have la : AnalyticAt ℂ left 0 := by
    let e := fun a b => ((jac_an y hu a i).mul (jac_an y hu b j)).mul (ra a b)
    exact ((e 0 0).add (e 0 1)).add ((e 1 0).add (e 1 1))
  have H : left =ᶠ[𝓝 0] cmp n y k i j := by
    apply from_reals _ _ la (reg_cmp ..)
    have hr := ((show AnalyticAt ℂ t (z 0) from
      (((ContinuousLinearMap.proj 0 : Point →L[ℂ] ℂ).analyticAt _).pow 2).add
      (((ContinuousLinearMap.proj 1 : Point →L[ℂ] ℂ).analyticAt _).pow 2)).comp (shift_an y))
    filter_upwards [hr.continuousAt.eventually_ne (nonzero y hu)] with x hx r er
    let w := fun a : I => y a+r a.succ
    have zw : z x=embed w := by rw [← er]; funext a; change (y a:ℂ)+(r a.succ:ℂ)=((y a+r a.succ:ℝ):ℂ); push_cast; rfl
    have hw : t (embed w)≠0 := zw ▸ (show t (z x)≠0 from hx)
    have target := congrFun (congrFun (cmp_read n y k x) i) j
    change pullTensor (z x) (fun a b => cmp (!n) (opposite y) k a b (step y x)) i j=_
    rw [cmp_read,opp_shift,target]
    change pullTensor (z x) (if k then freeMetric h (freeVelocity (!n)) (x 0,invert (z x))
      else extrinsic (!n) (invert (z x))) i j=
      (if k then freeMetric h (freeVelocity n) (x 0,z x) else extrinsic n (z x)) i j
    rw [zw]; cases k
    · exact (prescribed_forms_overlap n w hw i j).2
    · exact congrFun (congrFun (FreeOverlap.free_metric_overlap n w hw (x 0)) i) j
  simp only [pull,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Matrix.map_apply,J,Bmat,Matrix.of_apply]
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [(continuous_snd.continuousAt (x := (0:Event))).tendsto H] with p hp
  let a := fun i j => jac (z p.2) i j
  let b := fun i j => F i j p.2
  change (a 0 i*b 0 0+a 1 i*b 1 0)*a 0 j+(a 0 i*b 0 1+a 1 i*b 1 1)*a 1 j=cmp n y k i j p.2
  have E : (a 0 i*a 0 j*b 0 0+a 0 i*a 1 j*b 0 1)+(a 1 i*a 0 j*b 1 0+a 1 i*a 1 j*b 1 1)=_ := hp
  rw [← E]; ring

/-- Both prescribed tensor coefficients agree as actual analytic germs
across inversion, including off the initial two-sphere. -/
theorem prescribed_tensor_germs (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) :
    pull y hu (CollarBackground.g (!n) (opposite y))=CollarBackground.g n y ∧
    pull y hu (CollarTerms.T0 (!n) (opposite y))=CollarTerms.T0 n y := by
  exact ⟨by simpa only [Btrue] using common n y hu true,
    by simpa only [Bfalse] using common n y hu false⟩
end Treelabs.BackgroundOverlap
