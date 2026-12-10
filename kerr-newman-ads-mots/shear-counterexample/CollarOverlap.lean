import TransitionDerivative
noncomputable section
namespace Treelabs.CollarOverlap
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.SeedTime Treelabs.SeedCharts Treelabs.CollarFields
open Treelabs.BackgroundOverlap Treelabs.GermPullback Treelabs.InversionGerm Treelabs.CollarProgram
open Treelabs.InitialRestriction Treelabs.Cauchy Treelabs.Nagumo Treelabs.RadialGauss Filter
open scoped Topology Matrix BigOperators
set_option maxHeartbeats 1800000
def act {R : Type} [CommRing R] (j : I → I → R) (u : Slot → R) : Slot → R
  | .p i => ∑ a,j a i*u (.p a)
  | .w i => ∑ a,j a i*u (.w a)
  | s => u s
def candidate (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) :=
  act (J y hu) (fun i => (transition y hu).pull (U (!n) (opposite y) i))
def surface : A →+* A := restrict.comp exchange.pull
private theorem liftCorner (n : Bool) (y : I → ℝ) (i : Slot) :
    AnalyticAt ℂ (fun x : X => seedCorner n y i (angularMap x)) 0 := by
  apply AnalyticAt.comp (g := seedCorner n y i) (f := angularMap) _ (angularMap.analyticAt _)
  simpa using (prescribed_data_analytic n y).2 i
private theorem origin (d : Background) (v : Slot → Field) (z : Point) (i : Slot) :
    canonical d v 0 i z=v i z := by simp [canonical,total,zero_pow_eq,series,formal]
private theorem initial_chart (n : Bool) (y : I → ℝ) (i : Slot) :
    surface (U n y i)=lift _ (liftCorner n y i) := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun p => origin _ _ (angularMap p.2) i
private theorem initial_opposite (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) (i : Slot) :
    let f := fun x : X => seedCorner (!n) (opposite y) i (angle y (angularMap x))
    ∃ hf : AnalyticAt ℂ f 0, surface ((transition y hu).pull (U (!n) (opposite y) i))=lift f hf := by
  let v := seedCorner (!n) (opposite y) i
  have a : AnalyticAt ℂ v (angle y (angularMap 0)) := by rw [map_zero,angle_zero]; exact (prescribed_data_analytic ..).2 i
  have ang : AnalyticAt ℂ (angle y) (angularMap 0) := by rw [map_zero]; exact analytic_angle y hu
  refine ⟨a.comp (f := fun x : X => angle y (angularMap x)) (ang.comp (angularMap.analyticAt _)),?_⟩
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun p => origin _ _ (angle y (angularMap p.2)) i
private theorem corner_transform (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) (i : Slot) :
    let z := embed y
    let v := fun j => seedCorner (!n) (opposite y) j 0
    act (jac z) v i=seedCorner n y i 0 := by
  let z := embed y
  have hg : pullTensor z (h (invert z))=h z := by funext i j; exact seed_surface_overlap y hu i j
  have ha : pullTensor z (areaSecond (!n) (invert z))=areaSecond n z := by
    funext i j; exact (prescribed_forms_overlap n y hu i j).1
  have ht : pullTensor z (extrinsic (!n) (invert z))=extrinsic n z := by
    funext i j; exact (prescribed_forms_overlap n y hu i j).2
  cases i with
  | u | z | v => rfl
  | p i => simp [act,seedCorner]
  | w i =>
    have H := connection_overlap n y hu i
    simpa [act,seedCorner,shift,opp_embed,pullCov,tr2,Fin.sum_univ_two,z] using H
  | e => simpa only [act,seedCorner,shift,add_zero,opp_embed,z] using (signed_fields_overlap n z hu (center_data y)).1
  | b => simpa only [act,seedCorner,shift,add_zero,opp_embed,z] using (signed_fields_overlap n z hu (center_data y)).2
  | h =>
    have e := FreeOverlap.meanPull z hu (h (invert z)) (areaSecond (!n) (invert z))
    rw [hg,ha] at e
    simpa [act,seedCorner,shift,opp_embed,FreeOverlap.mean,z] using e.symm
  | tau =>
    have e := FreeOverlap.meanPull z hu (h (invert z)) (extrinsic (!n) (invert z))
    rw [hg,ht] at e
    simpa [act,seedCorner,shift,opp_embed,FreeOverlap.mean,z] using e.symm
private theorem centered (n : Bool) (y w : I → ℝ) (z : Point) (h : shift y z=embed w) (i : Slot) :
    seedCorner n y i z=seedCorner n w i 0 := by
  have h0 : shift w 0=embed w := by simp [shift]
  cases i <;> simp only [seedCorner,h,h0]
private theorem profile_transform (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) (i : Slot) :
    (fun x : X => act (jac (shiftX y x)) (fun j => seedCorner (!n) (opposite y) j (angle y (angularMap x))) i)
      =ᶠ[𝓝 0] fun x => seedCorner n y i (angularMap x) := by
  let z := shiftX y
  let v := fun j (x : X) => seedCorner (!n) (opposite y) j (angle y (angularMap x))
  have reg (j : Slot) : AnalyticAt ℂ (v j) 0 := (initial_opposite n y hu j).choose
  have an : AnalyticAt ℂ (fun x : X => act (jac (z x)) (fun k => v k x) i) 0 := by
    cases i with
    | p i =>
      simp only [act,Fin.sum_univ_two]
      exact ((jac_an y hu 0 i).mul (reg (.p 0))).add ((jac_an y hu 1 i).mul (reg (.p 1)))
    | w i =>
      simp only [act,Fin.sum_univ_two]
      exact ((jac_an y hu 0 i).mul (reg (.w 0))).add ((jac_an y hu 1 i).mul (reg (.w 1)))
    | u => exact reg .u
    | z => exact reg .z
    | b => exact reg .b
    | v => exact reg .v
    | h => exact reg .h
    | e => exact reg .e
    | tau => exact reg .tau
  apply from_reals _ _ an (liftCorner ..)
  have loc : ContinuousAt (t ∘ z) 0 := ((show AnalyticAt ℂ t (z 0) from
      (((ContinuousLinearMap.proj 0 : Point →L[ℂ] ℂ).analyticAt _).pow 2).add
      (((ContinuousLinearMap.proj 1 : Point →L[ℂ] ℂ).analyticAt _).pow 2)).comp (shift_an y)).continuousAt
  filter_upwards [loc.eventually_ne (nonzero y hu)] with x hx r er
  let w := fun a : I => y a+r a.succ
  have zw : z x=embed w := by rw [← er]; funext a; change (y a:ℂ)+(r a.succ:ℂ)=((y a+r a.succ:ℝ):ℂ); push_cast; rfl
  have tgt (j : Slot) : seedCorner n y j (angularMap x)=seedCorner n w j 0 := by
    exact centered n y w _ zw j
  have src (j : Slot) : v j x=seedCorner (!n) (opposite w) j 0 := by
    have pos : shift (opposite y) (angle y (angularMap x))=embed (opposite w) := by
      rw [opp_embed,← zw]; exact opp_shift y x
    exact centered (!n) _ _ _ pos j
  have he := corner_transform n w (zw ▸ (show t (z x)≠0 from hx)) i
  change act (jac (z x)) (fun j => v j x) i=_
  simp only [zw,src,tgt]; exact he

/-- The actual tensorially transformed solution and the canonical solution
agree on the entire initial two-dimensional corner as analytic germs. -/
theorem initial_overlap (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) (i : Slot) :
    surface (candidate n y hu i)=surface (U n y i) := by
  let m := transition y hu
  let v := fun i => m.pull (U (!n) (opposite y) i)
  have E (j : Slot) := (initial_opposite n y hu j).choose_spec
  have Jac (a b : I) : surface (J y hu a b)=J y hu a b := rfl
  have mapAct : surface (act (J y hu) v i)=act (J y hu) (fun j => surface (v j)) i := by
    cases i <;> simp only [act,map_sum,map_mul,Jac]
  change surface (act (J y hu) v i)=_
  rw [mapAct,initial_chart]
  dsimp only [v,m]; simp only [E]
  have proof := (continuous_snd.continuousAt (x := (0:Event))).tendsto (profile_transform n y hu i)
  cases i <;> (simp only [act,Fin.sum_univ_two] at proof ⊢; apply Subtype.ext; apply Germ.coe_eq.mpr; exact proof)
end Treelabs.CollarOverlap
