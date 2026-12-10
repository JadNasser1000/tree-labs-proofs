module
public import KerrNewmanAdSMOTS.GeometricStability

/-! Ordinary ambient spacetime charts along the original action sphere.
Reparametrization carries the pulled-back metric, physical normals, connection
and geometric stability to the regular disks used in the inequality. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Real Set Filter Function AxialSphere RotationAtlas SphereHorizon EmbeddedTube TubeNormal TubeDifferential LatitudePatch
open PoleTensors (Plane)
open scoped Topology ContDiff

/-- The local physical data at a point in either original sphere chart.
The magnetic equation uses its square so either choice of orthonormal
orientation on the tangent plane can be used to read the normal flux. -/
structure SpacetimeDisk {A : SmoothAction} (D : NativeData A) (v : NativeScalar A) (y : Sphere) where
  a : ℝ
  unit : a^2=1
  inside : y∈domain a
  ambient : V → TubeNormal.Form
  X : Plane → V
  k : Plane → V
  l : Plane → V
  metricReg : ContDiffAt ℝ 4 ambient (X (coords a y))
  surfaceReg : ContDiffAt ℝ 4 X (coords a y)
  outgoingReg : ContDiffAt ℝ 4 k (coords a y)
  incomingReg : ContDiffAt ℝ 4 l (coords a y)
  symmetric : ∀ᶠ z in 𝓝 (X (coords a y)), ∀ u w, ambient z u w=ambient z w u
  metric : ∀ᶠ q in 𝓝 (coords a y), ∀ u w, ambient (X q) (fderiv ℝ X q u) (fderiv ℝ X q w)=(originalDisk A a).q q u w
  normals : ∀ᶠ q in 𝓝 (coords a y), NormalFrame (ambient (X q)) (fderiv ℝ X q) (k q) (l q)
  connection : ∀ᶠ q in 𝓝 (coords a y), ∀ u, (if a=1 then D.connection.plus else D.connection.minus) q u=
    -covariantLower ambient (X q) (fderiv ℝ X q u) (k q) (l q) (fderiv ℝ k q u)
  equations : AmbientSources.EquationsAt ambient D.Λ (X (coords a y))
  electric : let q := coords a y; D.electric.fn y=equations.maxwell (k q) (l q)
  matter : let q := coords a y; D.matter.fn y=8*π*equations.matter (k q) (l q)
  magnetic : let q := coords a y; let G := (originalDisk A a).q q
    ∀ u w, G u u=1 → G u w=0 → G w w=1 →
      (D.magnetic.fn y)^2=(equations.maxwell (fderiv ℝ X q u) (fderiv ℝ X q w))^2
  stability : PastNullStable ambient X k l (v.fn ∘ embed a unit) (coords a y)

namespace SpacetimeDisk
variable {A : SmoothAction} {D : NativeData A} {v : NativeScalar A} (C : Adaptation A)
variable (x : ℝ)
def parametrization := C.rotation.equiv.symm ∘ embed 1 (by norm_num)
def center := parametrization C (patch (D.horizon C) x 0)
variable (B : SpacetimeDisk D v (center (D:=D) C x))

def nativeChart := coords B.a ∘ parametrization C

theorem coord_smooth : ContDiffAt ℝ ∞ (nativeChart C x B) (patch (D.horizon C) x 0) :=
  smooth_coords (C.inverse 1 (by norm_num)).contDiffAt B.a B.inside

private theorem nearby : ∀ᶠ q in 𝓝 (patch (D.horizon C) x 0), parametrization C q∈domain B.a :=
  ((C.rotation.equiv.symm.continuous.comp (CircleIsometry.open_chart 1 (by norm_num)).continuous).tendsto _).eventually
    ((CircleIsometry.domain_open B.a).mem_nhds B.inside)

theorem pulled_tensors : ∀ᶠ q in 𝓝 (patch (D.horizon C) x 0), ∀ u w : Plane,
    let f := nativeChart C x B; let L := fderiv ℝ f q
    (D.horizon C).metric.north.q q u w=(originalDisk A B.a).q (f q) (L u) (L w) ∧
    (D.horizon C).form.north q u=(if B.a=1 then D.connection.plus else D.connection.minus) (f q) (L u) := by
  let T := D.connection.tensors D.metric
  filter_upwards [nearby C x B] with q inside
  intro u w
  have eq := T.atPlot_chart (P:=parametrization C) ((C.inverse 1 (by norm_num)).contDiffAt (x:=q)) B.unit inside
  change (T.atPlot (parametrization C) q).1 u w=_ ∧ (T.atPlot (parametrization C) q).2 u=_
  rw [eq]; change (T.inChart B.a _).1 _ _=_ ∧ (T.inChart B.a _).2 _=_
  rw [D.connection.native_metric,D.connection.native_form]; exact ⟨rfl,rfl⟩

def adapted : EmbeddedDisk (D.horizon C) x := by
  let f := nativeChart C x B
  have smooth : ContDiffAt ℝ 4 f (patch (D.horizon C) x 0) := (coord_smooth C x B).of_le (by simp)
  have near := smooth.continuousAt.tendsto
  refine { ambient := B.ambient, X := B.X ∘ f, k := B.k ∘ f, l := B.l ∘ f
           metricReg := B.metricReg, surfaceReg := (show ContDiffAt ℝ 4 B.X (f (patch (D.horizon C) x 0)) from B.surfaceReg).comp _ smooth
           outgoingReg := (show ContDiffAt ℝ 4 B.k (f (patch (D.horizon C) x 0)) from B.outgoingReg).comp _ smooth, incomingReg := (show ContDiffAt ℝ 4 B.l (f (patch (D.horizon C) x 0)) from B.incomingReg).comp _ smooth
           symmetric := B.symmetric, metric := ?_, normals := ?_, connection := ?_ }
  · filter_upwards [near.eventually B.metric,near.eventually (B.surfaceReg.eventually (by decide)),
      smooth.eventually (by decide),pulled_tensors C x B] with q met sx sf field
    intro u w
    rw [fderiv_comp _ (sx.differentiableAt (by decide)) (sf.differentiableAt (by decide))]
    exact (met _ _).trans (field u w).1.symm
  · filter_upwards [near.eventually B.normals,near.eventually (B.surfaceReg.eventually (by decide)),smooth.eventually (by decide)] with q fr sx sf
    rw [fderiv_comp _ (sx.differentiableAt (by decide)) (sf.differentiableAt (by decide))]
    exact ⟨fun u => fr.orthogonal _,fr.kk,fr.kl,fr.ll⟩
  · filter_upwards [near.eventually B.connection,near.eventually (B.surfaceReg.eventually (by decide)),
      near.eventually (B.outgoingReg.eventually (by decide)),smooth.eventually (by decide),pulled_tensors C x B] with q form sx sk sf field
    intro u
    rw [fderiv_comp _ (sx.differentiableAt (by decide)) (sf.differentiableAt (by decide)),
      fderiv_comp _ (sk.differentiableAt (by decide)) (sf.differentiableAt (by decide))]
    exact (field u u).2.trans (form _)

theorem stable_adaptation :
    let P := adapted C x B
    PastNullStable P.ambient P.X P.k P.l ((NativeData.scalar C v).fn ∘ embed 1 (by norm_num))
      (patch (D.horizon C) x 0) := by
  let f := nativeChart C x B
  dsimp only
  intro φ Y K anchor regφ regY regK det leaf null
  have map0 : f (φ 0)=coords B.a (center (D:=D) C x) := by rw [anchor]; rfl
  have sf : ContDiffAt ℝ 3 f (φ 0) := by rw [anchor]; exact (coord_smooth C x B).of_le (by simp)
  apply B.stability (f ∘ φ) Y K map0 (sf.comp 0 regφ) regY regK det _ null
  have ts : Tendsto (fun p : V => φ (proj 2 p)) (𝓝 0) (𝓝 (patch (D.horizon C) x 0)) := by
    have cp : Tendsto (proj 2) (𝓝 (0:V)) (𝓝 0) := by simpa only [map_zero] using (proj 2).continuous.tendsto 0
    exact anchor ▸ regφ.continuousAt.tendsto.comp cp
  filter_upwards [leaf,ts.eventually (nearby C x B)] with p vals inside
  refine ⟨vals.1,vals.2.1,vals.2.2.trans ?_⟩
  have eq := right_inv B.a B.unit _ inside
  change (-v.fn (parametrization C (φ (proj 2 p)))) • _=(-v.fn (embed B.a B.unit (coords B.a (parametrization C (φ (proj 2 p)))))) • _
  rw [eq]; rfl

end SpacetimeDisk
end KerrNewmanAdSMOTS.SphereOrbits
