module
public import KerrNewmanAdSMOTS.AreaAction
public import KerrNewmanAdSMOTS.PeriodicOrbits
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Local transverse sections for the actual time action, in either orientation
of an initial Cartesian chart. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.OrbitSlice
open Set Filter Function Topology AreaAction
open PoleTensors (Plane)
open scoped Topology ContDiff
variable (C : Chart) (p : Plane)

private def normal : Plane := (-(C.velocity p).2,(C.velocity p).1)
private def arc (r : ℝ) : Plane := p+r • normal C p
private def params (z : Plane) : AreaAction.Space := (z.1,arc C p z.2)
private def matrix : Plane →L[ℝ] Plane :=
  fstL.smulRight (C.velocity p)+sndL.smulRight (normal C p)

private theorem nonzero_normal (reg : C.velocity p≠0) :
    wedge (C.velocity p) (normal C p)≠0 := by
  intro e
  change (C.velocity p).1*(C.velocity p).1-(C.velocity p).2*(-(C.velocity p).2)=0 at e
  apply reg
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> nlinarith [sq_nonneg (C.velocity p).1,sq_nonneg (C.velocity p).2]

private theorem matrix_injective (reg : C.velocity p≠0) : Injective (matrix C p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have first := congrArg Prod.fst hv
  have second := congrArg Prod.snd hv
  change v.1*(C.velocity p).1+v.2*(-(C.velocity p).2)=0 at first
  change v.1*(C.velocity p).2+v.2*(C.velocity p).1=0 at second
  have w := nonzero_normal C p reg
  rw [wedge_eval] at w
  change (C.velocity p).1*(C.velocity p).1-(C.velocity p).2*(-(C.velocity p).2)≠0 at w
  apply Prod.ext
  · apply (mul_eq_zero.mp (show v.1*((C.velocity p).1*(C.velocity p).1-(C.velocity p).2*(-(C.velocity p).2))=0 by
      linear_combination (C.velocity p).1*first+(C.velocity p).2*second)).resolve_right w
  · apply (mul_eq_zero.mp (show v.2*((C.velocity p).1*(C.velocity p).1-(C.velocity p).2*(-(C.velocity p).2))=0 by
      linear_combination -(C.velocity p).2*first+(C.velocity p).1*second)).resolve_right w

private theorem plane_patch (reg : C.velocity p≠0) :
    map (C.flow ∘ params C p) (𝓝 (0:Plane))=𝓝 p := by
  let D : Plane →L[ℝ] AreaAction.Space := fstL.prod (sndL.smulRight (normal C p))
  have dpar : HasFDerivAt (params C p) D 0 := by
    exact fstL.hasFDerivAt.prodMk ((sndL.smulRight (normal C p)).hasFDerivAt.const_add p)
  have origin : params C p 0=(0,p) := by simp [params,arc]
  have regular : ContDiffAt ℝ 2 C.flow (params C p 0) := origin.symm ▸ C.reg p
  have dc := (regular.differentiableAt (by decide)).hasFDerivAt.comp 0 dpar
  rw [origin] at dc
  have eq : (fderiv ℝ C.flow (0,p)).comp D=matrix C p := by
    apply ContinuousLinearMap.ext
    intro v
    have de : D v=v.1 • tick+spatial (v.2 • normal C p) := by ext <;> simp [D,tick,spatial,fstL,sndL]
    change fderiv ℝ C.flow (0,p) (D v)=_
    rw [de,map_add,map_smul]
    exact congrArg (_+·) (C.initial p _)
  rw [eq] at dc
  let L := ((matrix C p).toLinearMap.linearEquivOfInjective (matrix_injective C p reg) rfl).toContinuousLinearEquiv
  have dL : HasFDerivAt (C.flow ∘ params C p) (L : Plane →L[ℝ] Plane) 0 := dc
  have sm : ContDiff ℝ 2 (params C p) := contDiff_fst.prodMk
    (contDiff_const.add (contDiff_snd.smul contDiff_const))
  have smc := regular.comp 0 sm.contDiffAt
  have strict := smc.hasStrictFDerivAt dL (by decide)
  simpa only [comp_apply,origin,C.atZero] using strict.map_nhds_eq_of_equiv

variable {X : Type*} [TopologicalSpace X] (F : PeriodicOrbits.Flow X)
    (e : Plane → X) (he : IsOpenEmbedding e) (H : X → ℝ)

include he in
theorem regular_patch (reg : C.velocity p≠0) {sign : ℝ} (hsign : sign≠0)
    (dH : ∀ q, HasFDerivAt (H ∘ e) (sign • C.form q) q)
    (germ : (fun z : AreaAction.Space => e (C.flow z)) =ᶠ[𝓝 (0,p)]
      fun z => F.act z.1 (e z.2))
    (hinv : ∀ t x, H (F.act t x)=H x) :
    𝓝 (H (e p)) ≤ map H (𝓝 (e p)) ∧
      ∃ U, IsOpen U ∧ e p ∈ U ∧ ∀ y∈U, ∀ z∈U, H y=H z → ∃ t, F.act t y=z := by
  let a := arc C p
  let h := (H ∘ e) ∘ a
  have a0 : a 0=p := by simp [a,arc]
  have ac : ContDiff ℝ 1 a := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc : ContDiff ℝ 1 (H ∘ e) := contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun q => sign • C.form q,C.form_diff.continuous.const_smul sign,dH⟩
  have ad : HasDerivAt a (normal C p) 0 := by
    exact ((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const (normal C p))).congr_deriv (by simp)
  have hd := (dH p).comp_hasDerivAt_of_eq 0 ad a0.symm
  have nz : (sign • C.form p) (normal C p)≠0 :=
    mul_ne_zero hsign (mul_ne_zero (C.positive p).ne' (nonzero_normal C p reg))
  have st := ((hc.comp ac).contDiffAt (x:=0)).hasStrictDerivAt hd (by decide)
  have imageHeight := st.map_nhds_eq nz
  let inj := (st.hasStrictFDerivAt_equiv nz).toOpenPartialHomeomorph h
  have center : (0:ℝ)∈inj.source := (st.hasStrictFDerivAt_equiv nz).mem_toOpenPartialHomeomorph_source
  constructor
  · have ea : Tendsto (e ∘ a) (𝓝 0) (𝓝 (e p)) := by simpa only [comp_apply,a0] using (he.continuous.comp ac.continuous).tendsto (0:ℝ)
    calc
      _ = map h (𝓝 0) := by simpa [h,comp_apply,a0] using imageHeight.symm
      _ ≤ _ := by change map (H ∘ (e ∘ a)) _ ≤ _
                  rw [← map_map]; exact map_mono ea
  · let f := fun z : Plane => e (C.flow (params C p z))
    have fm : map f (𝓝 0)=𝓝 (e p) := by
      change map (e ∘ (C.flow ∘ params C p)) (𝓝 0)=_
      rw [← map_map,plane_patch C p reg,he.map_nhds_eq]
    have par : Continuous (params C p) := continuous_fst.prodMk (ac.continuous.comp continuous_snd)
    have po : params C p 0=(0,p) := by simp [params,arc]
    have g := germ.comp_tendsto (show Tendsto (params C p) (𝓝 0) (𝓝 (0,p)) by simpa only [← po] using par.tendsto (0:Plane))
    let V := {z : Plane | z.2 ∈ inj.source ∧ f z=F.act z.1 (e (a z.2))}
    have left : ∀ᶠ z : Plane in 𝓝 0, z.2∈inj.source :=
      (continuous_snd.tendsto (0:Plane)).eventually (inj.open_source.mem_nhds center)
    have nb : V∈𝓝 0 := left.and g
    have im : f '' V ∈ 𝓝 (e p) := fm ▸ image_mem_map nb
    obtain ⟨U,sub,op,pt⟩ := mem_nhds_iff.mp im
    refine ⟨U,op,pt,?_⟩
    intro y hy z hz eq
    obtain ⟨s,hs,rfl⟩ := sub hy
    obtain ⟨t,ht,rfl⟩ := sub hz
    have same : h s.2=h t.2 := by
      change H (e (a s.2))=H (e (a t.2))
      rwa [hs.2,ht.2,hinv,hinv] at eq
    have r : s.2=t.2 := inj.injOn hs.1 ht.1 same
    refine ⟨t.1-s.1,?_⟩
    rw [hs.2,ht.2,← F.add,sub_add_cancel,r]

end KerrNewmanAdSMOTS.OrbitSlice
