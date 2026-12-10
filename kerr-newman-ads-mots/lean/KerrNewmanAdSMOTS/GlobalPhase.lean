module
public import KerrNewmanAdSMOTS.PhaseGlue

/-! One global smooth angular observable is nonzero on every regular orbit.
At both fixed points it has an invertible differential in native coordinates. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits.Mode
open Filter Set Function MeasureTheory Topology AxialSphere RotationAtlas SpherePotential Complex Real
open PoleTensors (Plane)
open scoped Topology ContDiff
variable {A : SmoothAction}

def PoleAt (v : Mode A) (x : Sphere) : Prop :=
  ∃ (a : ℝ) (ha : a^2=1) (p : Plane), embed a ha p=x ∧ v.fn x=0 ∧
    Injective (fderiv ℝ (v.fn ∘ embed a ha) p)

theorem pole_mode (eff : Effective A) (P : Pole A) :
    ∃ v : Mode A, v.PoleAt (embed P.a P.sign P.p) := by
  obtain ⟨L,df⟩ := P.ambient_seed
  obtain ⟨B,act⟩ := P.positive_basis eff
  let e := embed P.a P.sign
  let p := P.p
  let g (y : ℝ × ℂ) := B.symm (L (y-(e p).val))
  have gs : ContDiff ℝ ∞ g := B.symm.contDiff.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))
  let v := average A g gs
  let f (q : Plane) := ∫ t in (0:ℝ)..1, P.tangent (-t) (L ((A.act t (e q)).val-(e p).val))
  have eq : v.fn ∘ e=B.symm ∘ f := by
    funext q
    let w (t : ℝ) := P.tangent (-t) (L ((A.act t (e q)).val-(e p).val))
    have cw : Continuous w := (P.tangent_smooth.continuous.comp continuous_neg).clm_apply
      (L.continuous.comp ((continuous_subtype_val.comp (A.joint.comp (continuous_id.prodMk continuous_const))).sub continuous_const))
    have move (t : ℝ) : phase (-t)*g (A.act t (e q)).val=B.symm (w t) := by
      apply B.injective; rw [B.apply_symm_apply]
      change B (Complex.exp _*B.symm _)=_
      rw [← act,B.apply_symm_apply]
    change (∫ t in (0:ℝ)..1, phase (-t)*g (A.act t (e q)).val)=B.symm (∫ t in (0:ℝ)..1, w t)
    simp_rw [move]
    exact B.symm.toContinuousLinearMap.intervalIntegral_comp_comm (cw.intervalIntegrable (μ:=volume) 0 1)
  have d : HasFDerivAt (v.fn ∘ e) (B.symm : Plane →L[ℝ] ℂ) p := by
    rw [eq]; exact B.symm.hasFDerivAt.comp p df
  have zero : v.fn (e p)=0 := by
    change (v.fn ∘ e) p=0; rw [eq]; change B.symm (f p)=0
    simp [f,e,p,P.fixed,map_zero]
  exact ⟨v,P.a,P.sign,p,rfl,zero,d.fderiv ▸ B.symm.injective⟩

private theorem pole_at_fixed (eff : Effective A) (x : Sphere) (fixed : ∀ t, A.act t x=x) :
    ∃ v : Mode A, v.PoleAt x := by
  have make (a : ℝ) (ha : a^2=1) (p : Plane) (rep : embed a ha p=x) := by
    let P : Pole A := ⟨a,ha,p,fun t => by rw [rep]; exact fixed t⟩
    exact rep ▸ pole_mode eff P
  rcases covers x with n|s
  · exact make 1 (by norm_num) _ (right_inv 1 (by norm_num) x n)
  · exact make (-1) (by norm_num) _ (right_inv (-1) (by norm_num) x s)

theorem PoleAt.scale_near {v w : Mode A} {x : Sphere} (h : v.PoleAt x) {k : ℂ} (nz : k≠0)
    (eq : w.fn =ᶠ[𝓝 x] fun y => k*v.fn y) : w.PoleAt x := by
  obtain ⟨a,ha,p,rep,zero,inj⟩ := h
  refine ⟨a,ha,p,rep,by simpa only [zero,mul_zero] using eq.self_of_nhds,?_⟩
  have localEq := eq.comp_tendsto (show Tendsto (embed a ha) (𝓝 p) (𝓝 x) by
    rw [← rep]; exact (CircleIsometry.open_chart a ha).continuous.tendsto p)
  have d := ((v.smooth a ha).differentiable (by simp) p).hasFDerivAt.const_smul k
  have dw : HasFDerivAt (w.fn ∘ embed a ha) (k • fderiv ℝ (v.fn ∘ embed a ha) p) p :=
    d.congr_of_eventuallyEq localEq
  rw [dw.fderiv]; intro u z e; exact inj (mul_left_cancel₀ nz e)

private theorem collar {H : Sphere → ℝ} (h : A.Potential H) (active : ∃ t x, A.act t x≠x)
    {x : Sphere} (fixed : ∀ t, A.act t x=x) {v : Mode A} (cap : v.PoleAt x) :
    ∃ ε>0, ∀ p, |H p-H x|<ε → p≠x → v.fn p≠0 := by
  obtain ⟨a,ha,p,rep,zero,inj⟩ := cap
  let g := v.fn ∘ embed a ha
  let E := ((fderiv ℝ g p).toLinearMap.linearEquivOfInjective inj
    (by simp [Plane,Complex.finrank_real_complex])).toContinuousLinearEquiv
  have smooth := (v.smooth a ha).contDiffAt (x:=p)
  have d : HasFDerivAt g (E : Plane →L[ℝ] ℂ) p := (smooth.differentiableAt (by simp)).hasFDerivAt
  let c := smooth.toOpenPartialHomeomorph g d (by simp)
  have cp : p∈c.source := smooth.mem_toOpenPartialHomeomorph_source d (by simp)
  have ec := CircleIsometry.open_chart a ha
  have fiber (y : Sphere) (eq : H y=H x) : y∈embed a ha '' c.source := by
    obtain ⟨t,et⟩ := (A.native.orbit_iff_height active h x y).mpr eq.symm
    exact ⟨p,cp,rep.trans ((fixed t).symm.trans et)⟩
  obtain ⟨U,o,pt,sub⟩ := height_neighbourhood h.1 (ec.isOpenMap _ c.open_source) fiber
  obtain ⟨ε,pos,b⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds pt)
  refine ⟨ε,pos,fun y hy ne zy => ?_⟩
  obtain ⟨q,hq,rfl⟩ := sub (b (by simpa only [Metric.mem_ball,Real.dist_eq] using hy))
  apply ne
  exact (congrArg (embed a ha) (c.injOn hq cp (show g q=g p from zy.trans (by change 0=v.fn (embed a ha p); rw [rep,zero])))).trans rep

/-- The same smooth function supplies longitude on all regular orbits and
smooth complex coordinates up to nonsingular rescaling at each pole. -/
theorem global (eff : Effective A) {H : Sphere → ℝ} (h : A.Potential H) (m : A.SmoothMetric)
    (active : ∃ t x, A.act t x≠x) :
    ∃ v : Mode A, (∀ x∈A.flow.moving, v.fn x≠0) ∧ ∀ x∉A.flow.moving, v.PoleAt x := by
  obtain ⟨a,b,ab,axes,full,reg⟩ := A.native.poles_and_range active h
  have extrema {x : Sphere} (hx : x∈({a,b} : Set Sphere)) : ∀ t, A.act t x=x := by
    have outside : x∉A.flow.moving := by change x∈A.native.flow.movingᶜ; rwa [axes]
    exact fun t => by_contra (fun ne => outside ⟨t,ne⟩)
  have fa := extrema (show a∈({a,b}:Set Sphere) from Or.inl rfl)
  have fb := extrema (show b∈({a,b}:Set Sphere) from Or.inr rfl)
  obtain ⟨L,capL⟩ := pole_at_fixed eff a fa
  obtain ⟨R,capR⟩ := pole_at_fixed eff b fb
  obtain ⟨e,ep,goodL⟩ := collar h active fa capL
  obtain ⟨d,dp,goodR⟩ := collar h active fb capR
  let s := min (min e d) (H b-H a)/4
  have sp : 0<s := div_pos (lt_min (lt_min ep dp) (sub_pos.mpr ab)) (by norm_num)
  have se : s<e := (div_lt_self (lt_min (lt_min ep dp) (sub_pos.mpr ab)) (by norm_num : 1<(4:ℝ))).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have sd : s<d := (div_lt_self (lt_min (lt_min ep dp) (sub_pos.mpr ab)) (by norm_num : 1<(4:ℝ))).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have gap : 4*s≤H b-H a := by dsimp [s]; linarith [min_le_right (min e d) (H b-H a)]
  let l := H a+s
  let r := H b-s
  have lr : l<r := by dsimp [l,r]; linarith
  have la : H a<l := by dsimp [l]; linarith
  have rb : r<H b := by dsimp [r]; linarith
  have regular : Icc l r⊆ H '' A.flow.moving := by
    change Icc l r⊆ H '' A.native.flow.moving; rw [reg]; exact fun _ hu => ⟨la.trans_le hu.1,hu.2.trans_lt rb⟩
  obtain ⟨M,mid⟩ := band h m active eff lr.le regular
  obtain ⟨x,_,xl⟩ := regular (left_mem_Icc.mpr lr.le)
  obtain ⟨y,_,yr⟩ := regular (right_mem_Icc.mpr lr.le)
  have left {p : Sphere} (hp : H p∈Ioc (H a) l) : L.fn p≠0 := goodL p
    (by rw [abs_of_pos (sub_pos.mpr hp.1)]; dsimp [l] at hp; linarith [hp.2])
    (fun eq => hp.1.ne (congrArg H eq).symm)
  have right {p : Sphere} (hp : H p∈Ico r (H b)) : R.fn p≠0 := goodR p
    (by rw [abs_of_neg (sub_neg.mpr hp.2)]; dsimp [r] at hp; linarith [hp.1])
    (fun eq => hp.2.ne (congrArg H eq))
  obtain ⟨F,k,δ,k0,d0,ds,low,high,transition⟩ := splice h m active L M
    (left (p:=x) (xl.symm ▸ ⟨la,le_rfl⟩)) (mid x (xl.symm ▸ ⟨le_rfl,lr.le⟩)) (half_pos sp)
  have innerF {p : Sphere} (hp : H p∈Ioc (H a) r) : F.fn p≠0 := by
    by_cases bl : H p≤H x-δ
    · rw [low p bl]; exact left ⟨hp.1,by linarith⟩
    by_cases br : H x+δ≤H p
    · rw [high p br]; exact mul_ne_zero k0 (mid p ⟨by linarith,hp.2⟩)
    exact transition p ⟨lt_of_not_ge bl,lt_of_not_ge br⟩
  obtain ⟨G,k',δ',k0',d0',ds',low',high',between⟩ := splice h m active F R
    (innerF (p:=y) (yr.symm ▸ ⟨la.trans lr,le_rfl⟩)) (right (yr.symm ▸ ⟨le_rfl,rb⟩)) (half_pos sp)
  refine ⟨G,?_,?_⟩
  · intro p moving
    have ri : H p∈Ioo (H a) (H b) := reg ▸ (show H p∈H '' A.native.flow.moving from ⟨_,moving,rfl⟩)
    by_cases bl : H p≤H y-δ'
    · rw [low' p bl]; exact innerF ⟨ri.1,by linarith⟩
    by_cases br : H y+δ'≤H p
    · rw [high' p br]; exact mul_ne_zero k0' (right ⟨by linarith,ri.2⟩)
    exact between p ⟨lt_of_not_ge bl,lt_of_not_ge br⟩
  · intro p hp
    have member : p∈({a,b}:Set Sphere) := axes ▸ hp
    rcases member with ha|hb
    · subst p
      apply capL.scale_near one_ne_zero
      have e1 : H a<H x-δ := by rw [xl]; dsimp [l]; linarith
      have e2 : H a<H y-δ' := by rw [yr]; dsimp [r]; linarith
      filter_upwards [h.1.continuousAt.eventually_lt_const e1,h.1.continuousAt.eventually_lt_const e2] with p h1 h2
      rw [low' p h2.le,low p h1.le,one_mul]
    · change p=b at hb; subst p
      apply capR.scale_near k0'
      have e1 : H y+δ'<H b := by rw [yr]; dsimp [r]; linarith
      exact (h.1.continuousAt.eventually_const_lt e1).mono (fun p hp => high' p hp.le)
end KerrNewmanAdSMOTS.SphereOrbits.Mode
