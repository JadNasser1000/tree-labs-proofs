module
public import KerrNewmanAdSMOTS.TransportAtlas
public import KerrNewmanAdSMOTS.AmbientSources

/-! Horizon fields in arbitrary native stereographic coordinates. The
adapted metric, normal connection, fluxes and deformation speed used in the
sphere inequality are constructed here by tensor and scalar transport. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Set Filter Function Topology AxialSphere RotationAtlas ActionMetric AreaAction NativeTensors
open PoleTensors (Plane Form Tensor)
open scoped Topology ContDiff

def originalDisk (A : SmoothAction) (d : ℝ) := if d=1 then A.plus else A.minus

structure NativeForm (A : SmoothAction) where
  plus : Plane → Form
  minus : Plane → Form
  plusReg : ContDiff ℝ ∞ plus
  minusReg : ContDiff ℝ ∞ minus
  overlap : ∀ p : Plane, p≠0 → ∀ w, minus p w=plus (SphereAtlas.inversion p) (fderiv ℝ SphereAtlas.inversion p w)
  invariant : ∀ d (hd : d^2=1) p, let f := if d=1 then plus else minus
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ w, f p w=f (localAction A.act d hd (t,p)) (jac (localAction A.act d hd) (t,p) (spatial w))

structure Riemannian (A : SmoothAction) : Prop where
  symmetric : ∀ d, d^2=1 → ∀ p u v, (originalDisk A d).q p u v=(originalDisk A d).q p v u
  positive : ∀ d, d^2=1 → ∀ p u, u≠0 → 0<(originalDisk A d).q p u u

namespace NativeForm
variable {A : SmoothAction} (Ω : NativeForm A)

def tensors (m : A.SmoothMetric) : Pair where
  north p := (A.plus.q p,Ω.plus p)
  south p := (A.minus.q p,Ω.minus p)
  northReg := m.1.prodMk Ω.plusReg
  southReg := m.2.prodMk Ω.minusReg
  overlap p hp := Prod.ext (ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => A.overlap p hp u v)
    (ContinuousLinearMap.ext fun w => Ω.overlap p hp w)

theorem native_metric (m : A.SmoothMetric) (d : ℝ) (p : Plane) :
    ((Ω.tensors m).inChart d p).1=(originalDisk A d).q p := by
  unfold Pair.inChart originalDisk; split <;> rfl

theorem native_form (m : A.SmoothMetric) (d : ℝ) (p : Plane) :
    ((Ω.tensors m).inChart d p).2=(if d=1 then Ω.plus else Ω.minus) p := by
  unfold Pair.inChart; split <;> rfl

theorem preserved (m : A.SmoothMetric) : (Ω.tensors m).Invariant A := by
  intro d hd p
  have at0 : A.act 0 (embed d hd p)∈domain d := A.identity _ ▸ chart_contains d hd p
  have near := (A.continuousTime _).eventually ((CircleIsometry.domain_open d).mem_nhds at0)
  filter_upwards [A.isometry d hd p,Ω.invariant d hd p,near] with t met form inside
  let F := localAction A.act d hd
  have df := ((A.local_smooth d hd (t,p) inside).differentiableAt (by simp)).hasFDerivAt.comp p
    ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
  have eq (u : Plane) : fderiv ℝ (fun z => F (t,z)) p u=jac F (t,p) (spatial u) := by
    change fderiv ℝ (F ∘ fun z => (t,z)) p u=_
    rw [df.fderiv]; rfl
  apply Prod.ext
  · apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro w
    change ((Ω.tensors m).inChart d p).1 u w=((Ω.tensors m).inChart d (F (t,p))).1 _ _
    rw [Ω.native_metric,Ω.native_metric]
    change _=(originalDisk A d).q (F (t,p)) (fderiv ℝ (fun z => F (t,z)) p u) (fderiv ℝ (fun z => F (t,z)) p w)
    rw [eq,eq]; exact met u w
  · apply ContinuousLinearMap.ext; intro u
    change ((Ω.tensors m).inChart d p).2 u=((Ω.tensors m).inChart d (F (t,p))).2 _
    rw [Ω.native_form,Ω.native_form]
    change _=(if d=1 then Ω.plus else Ω.minus) (F (t,p)) (fderiv ℝ (fun z => F (t,z)) p u)
    rw [eq]; exact form u

end NativeForm

namespace RotationCoordinate
variable {A : SmoothAction} {H : Sphere → ℝ} (R : RotationCoordinate A H)

theorem parametrization_immersion (sf : SphereSmooth (fun x => (R.equiv x).val))
    (si : SphereSmooth (fun x => (R.equiv.symm x).val)) (a : ℝ) (ha : a^2=1) (p : Plane)
    (d : ℝ) (hd : d^2=1) (inside : Pair.parametrization A R a ha p∈domain d) :
    Injective (fderiv ℝ (coords d ∘ Pair.parametrization A R a ha) p) := by
  let P := Pair.parametrization A R a ha
  let f := coords d ∘ P
  let g := coords a ∘ R.equiv ∘ embed d hd
  have rep : embed d hd (f p)=P p := right_inv d hd _ inside
  have idp : R.equiv (P p)=embed a ha p := R.equiv.apply_symm_apply _
  have good : R.equiv (embed d hd (f p))∈domain a := by rw [rep,idp]; exact chart_contains a ha p
  have gs : ContDiffAt ℝ ∞ g (f p) := smooth_coords ((sf d hd).contDiffAt) a good
  have fs : ContDiffAt ℝ ∞ f p := smooth_coords (si a ha).contDiffAt d inside
  have der := (gs.differentiableAt (by simp)).hasFDerivAt.comp p (fs.differentiableAt (by simp)).hasFDerivAt
  have cont : Continuous P := R.equiv.symm.continuous.comp (CircleIsometry.open_chart a ha).continuous
  have idnear : g ∘ f =ᶠ[𝓝 p] id := by
    filter_upwards [(cont.tendsto p).eventually ((CircleIsometry.domain_open d).mem_nhds inside)] with q hq
    change coords a (R.equiv (embed d hd (coords d (P q))))=q
    rw [right_inv _ _ _ hq]; exact (congrArg (coords a) (R.equiv.apply_symm_apply _)).trans (left_inv a ha _)
  have eq := (der.congr_of_eventuallyEq idnear.symm).unique (hasFDerivAt_id p)
  intro u w e
  have inv (v : Plane) : fderiv ℝ g (f p) (fderiv ℝ f p v)=v := congrArg (fun L : Plane →L[ℝ] Plane => L v) eq
  exact (inv u).symm.trans ((congrArg (fderiv ℝ g (f p)) e).trans (inv w))

def metricDisk (m : A.SmoothMetric) (Ω : NativeForm A) (pos : Riemannian A)
    (sf : SphereSmooth (fun x => (R.equiv x).val)) (si : SphereSmooth (fun x => (R.equiv.symm x).val))
    (a : ℝ) (ha : a^2=1) : StereographicMetric.Disk := by
  let D := Ω.tensors m
  let P := Pair.parametrization A R a ha
  have natural {p : Plane} (d : ℝ) (hd : d^2=1) (inside : P p∈domain d) (u w : Plane) :
      (D.atPlot P p).1 u w=(originalDisk A d).q (coords d (P p))
        (fderiv ℝ (coords d ∘ P) p u) (fderiv ℝ (coords d ∘ P) p w) := by
    rw [D.atPlot_chart (P:=P) (si a ha).contDiffAt hd inside]
    change (D.inChart d _).1 _ _=_
    rw [Ω.native_metric]; rfl
  refine { a := a, unit := ha, q := fun p => (D.atPlot P p).1
           smooth := (D.along_smooth (P:=P) (si a ha)).fst
           symmetric := ?_, positive := ?_, invariant := ?_ }
  · intro p u w
    have via (d : ℝ) (hd : d^2=1) (inside : P p∈domain d) := (natural d hd inside u w).trans
      ((pos.symmetric d hd _ _ _).trans (natural d hd inside w u).symm)
    rcases covers (P p) with n|s
    · exact via 1 (by norm_num) n
    · exact via (-1) (by norm_num) s
  · intro c s unit p u w
    exact congrArg (fun v : Fields => v.1 u w) (D.rotation_invariant A (Ω.preserved m) R si a ha unit p)
  · intro p u nz
    have via (d : ℝ) (hd : d^2=1) (inside : P p∈domain d) : 0<(D.atPlot P p).1 u u := by
      rw [natural d hd inside]
      apply pos.positive d hd
      simpa only [map_zero] using (R.parametrization_immersion sf si a ha p d hd inside).ne nz
    rcases covers (P p) with n|s
    · exact via 1 (by norm_num) n
    · exact via (-1) (by norm_num) s

def metric (m : A.SmoothMetric) (Ω : NativeForm A) (pos : Riemannian A)
    (sf : SphereSmooth (fun x => (R.equiv x).val)) (si : SphereSmooth (fun x => (R.equiv.symm x).val)) :
    SphereAtlas.Metric where
  north := R.metricDisk m Ω pos sf si 1 (by norm_num)
  south := R.metricDisk m Ω pos sf si (-1) (by norm_num)
  nsign := rfl
  ssign := rfl
  overlap p hp u v := congrArg (fun Q : Fields => Q.1 u v) ((Ω.tensors m).disk_overlap A R si hp)

def form (m : A.SmoothMetric) (Ω : NativeForm A) (pos : Riemannian A)
    (sf : SphereSmooth (fun x => (R.equiv x).val)) (si : SphereSmooth (fun x => (R.equiv.symm x).val)) :
    SphereAtlas.OneForm (R.metric m Ω pos sf si) where
  north p := ((Ω.tensors m).atPlot (Pair.parametrization A R 1 (by norm_num)) p).2
  south p := ((Ω.tensors m).atPlot (Pair.parametrization A R (-1) (by norm_num)) p).2
  nreg := ((Ω.tensors m).along_smooth (si 1 (by norm_num))).snd
  sreg := ((Ω.tensors m).along_smooth (si (-1) (by norm_num))).snd
  ninv c s unit p u := congrArg (fun v : Fields => v.2 u) ((Ω.tensors m).rotation_invariant A (Ω.preserved m) R si 1 (by norm_num) unit p)
  sinv c s unit p u := congrArg (fun v : Fields => v.2 u) ((Ω.tensors m).rotation_invariant A (Ω.preserved m) R si (-1) (by norm_num) unit p)
  overlap p hp u := congrArg (fun v : Fields => v.2 u) ((Ω.tensors m).disk_overlap A R si hp)

end RotationCoordinate
end KerrNewmanAdSMOTS.SphereOrbits
