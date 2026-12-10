module
public import KerrNewmanAdSMOTS.NormalPatch
public import KerrNewmanAdSMOTS.LeafConnection

/-! Constructing a normalized null tube from an ordinary regular disk of the
embedded surface, its induced metric, and its two supplied physical normals. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.LatitudePatch
open Real Set Filter Function AxialSphere SphereHorizon SphereAtlas TubeBound TubeDifferential EmbeddedTube
open PoleTensors (Plane)
open scoped Topology ContDiff

structure NormalFrame (g : TubeNormal.Form) (dX : Plane →L[ℝ] V) (k l : V) : Prop where
  orthogonal : ∀ u, g (dX u) k=0 ∧ g (dX u) l=0
  kk : g k k=0
  kl : g k l= -1
  ll : g l l=0

structure EmbeddedDisk (D : Data) (x : ℝ) where
  ambient : V → TubeNormal.Form
  X : Plane → V
  k : Plane → V
  l : Plane → V
  metricReg : ContDiffAt ℝ 4 ambient (X (patch D x 0))
  surfaceReg : ContDiffAt ℝ 4 X (patch D x 0)
  outgoingReg : ContDiffAt ℝ 4 k (patch D x 0)
  incomingReg : ContDiffAt ℝ 4 l (patch D x 0)
  symmetric : ∀ᶠ z in 𝓝 (X (patch D x 0)), ∀ a b, ambient z a b=ambient z b a
  metric : ∀ᶠ q in 𝓝 (patch D x 0), ∀ u v, ambient (X q) (fderiv ℝ X q u) (fderiv ℝ X q v)=D.metric.north.q q u v
  normals : ∀ᶠ q in 𝓝 (patch D x 0), NormalFrame (ambient (X q)) (fderiv ℝ X q) (k q) (l q)
  connection : ∀ᶠ q in 𝓝 (patch D x 0), ∀ u, D.form.north q u=
    -covariantLower ambient (X q) (fderiv ℝ X q u) (k q) (l q) (fderiv ℝ k q u)

namespace EmbeddedDisk
variable {D : Data} {x : ℝ} (B : EmbeddedDisk D x) (hx : x∈Ioo (-1:ℝ) 1)
local notation "N" => patch D x

private theorem affine_proj (p : V) : affine D x (proj 2 p)=affine D x p := by
  change (coord x _ ((proj 2 p) 2),_ *((proj 2 p) 3))=_
  rfl

private theorem near_leaf : Tendsto (proj 2) (𝓝 (0:V)) (𝓝 0) := by
  simpa only [map_zero] using (proj 2).continuous.tendsto 0

include hx

private theorem point_near : Tendsto (N ∘ proj 2) (𝓝 0) (𝓝 (N 0)) :=
  (patch_smooth D hx).continuousAt.tendsto.comp near_leaf

private theorem interior : ∀ᶠ p in 𝓝 (0:V), (affine D x p).1∈Ioo (-1:ℝ) 1 := by
  have cp := (affine_derivative D x (0:V)).continuousAt.fst
  have center : (affine D x 0).1=x := by simp [affine,coord]
  exact cp.eventually (isOpen_Ioo.mem_nhds (show (affine D x 0).1∈_ from center.symm ▸ hx))

private theorem composition {f : Plane → V} (sf : ContDiffAt ℝ 4 f (N 0)) (i : Nat) :
    ∀ᶠ p in 𝓝 (0:V), vec (f ∘ N) i (proj 2 p)=
      fderiv ℝ f (N (proj 2 p)) (fderiv ℝ N (proj 2 p) (axis i)) := by
  have sm : ContDiffAt ℝ 4 N 0 := (patch_smooth D hx).of_le (by simp)
  filter_upwards [(point_near hx).eventually (sf.eventually (by decide)),near_leaf.eventually (sm.eventually (by decide))] with p s n
  dsimp only [comp_apply] at s
  have eq := fderiv_comp (proj 2 p) (f:=N) (g:=f) (s.differentiableAt (by decide)) (n.differentiableAt (by decide))
  exact congrArg (fun L : V →L[ℝ] V => L (axis i)) eq

theorem geometry : ∀ᶠ p in 𝓝 (0:V), let q := proj 2 p; let a := N q
    let U := vec (B.X ∘ N) 2 q; let W := vec (B.X ∘ N) 3 q; let G := B.ambient (B.X a)
    let h := profileAt D (Surface.reduced D).f x (p 2)
    TubeNormal.Frame G U W (B.k a) (B.l a) ∧ G U U=h⁻¹ ∧ G U W=0 ∧ G W W=h := by
  filter_upwards [(point_near hx).eventually B.metric,(point_near hx).eventually B.normals,
    (near_leaf.eventually (interior (D:=D) hx)),composition hx B.surfaceReg 2,composition hx B.surfaceReg 3] with p met normal inside d2 d3
  let q := proj 2 p
  have val := normalized D hx inside
  have p2 : proj 2 p 2=p 2 := rfl
  dsimp only [comp_apply] at met normal
  dsimp only at val ⊢
  rw [d2,d3,met,met,met]
  obtain ⟨u,w,v,_,_⟩ := val
  rw [p2] at u v
  refine ⟨⟨?_,(normal.orthogonal _).1,(normal.orthogonal _).1,(normal.orthogonal _).2,
    (normal.orthogonal _).2,normal.kk,normal.kl,normal.ll⟩,u,w,v⟩
  unfold TubeNormal.det; rw [met,met,met,u,w,v]
  have fpos := (Surface.reduced D).hf_pos _ inside
  have nz : profileAt D (Surface.reduced D).f x (p 2)≠0 :=
    div_ne_zero (show (Surface.reduced D).f (affine D x p).1≠0 from (affine_proj (D:=D) (x:=x) p) ▸ fpos.ne')
      ((Surface.reduced D).hf_pos _ hx).ne'
  simp [nz]

def tube (v : Scalar) (pos : ∀ y, 0<v.fn y) : EmbeddedTube.Surface := by
  let s := Surface.speed D v
  have reg : ContDiffAt ℝ 4 N 0 := (patch_smooth D hx).of_le (by simp)
  have positive : 0<s x := by
    let y := sectionPoint ⟨D.polar.heightOfArea x,D.polar.inverse_maps.1 (Ioo_subset_Icc_self hx)⟩
    change 0<v.rep (height y); rw [v.at_point]; exact pos _
  exact {
    ambient := B.ambient, X := B.X ∘ N, k := B.k ∘ N, l := B.l ∘ N
    h := profileAt D (Surface.reduced D).f x, b := profileAt D s x
    metricReg := B.metricReg, surfaceReg := B.surfaceReg.comp 0 reg
    outgoingReg := B.outgoingReg.comp 0 reg, incomingReg := B.incomingReg.comp 0 reg
    profileReg := (profile_smooth D ((smooth_orbit D).contDiffAt (isOpen_Ioo.mem_nhds hx))).of_le (by simp)
    lapseReg := (profile_smooth D ((smooth_speed D v).contDiffAt (isOpen_Ioo.mem_nhds hx))).of_le (by simp)
    profileUnit := by simp [profileAt,profile,coord,((Surface.reduced D).hf_pos _ hx).ne']
    lapseUnit := by simp [profileAt,profile,coord,positive.ne']
    symmetric := B.symmetric, frame := (B.geometry hx).mono fun _ h => h.1
    induced := (B.geometry hx).mono fun _ h => h.2 }

theorem rotation_on_leaf (v : Scalar) (pos : ∀ y, 0<v.fn y) (i : Nat) (hi : 2 ≤ i) :
    let S := B.tube hx v pos
    ∀ᶠ p in 𝓝 (0:V), let q := proj 2 p
      S.normalRotation i q=D.form.north (N q) (fderiv ℝ N q (axis i)) := by
  let S := B.tube hx v pos
  filter_upwards [S.normal_form i hi,(point_near hx).eventually B.connection,
    composition hx B.surfaceReg i,composition hx B.outgoingReg i] with p eq form dx dk
  apply eq.trans
  change -covariantLower B.ambient _ (vec (B.X ∘ N) i _) _ _ (vec (B.k ∘ N) i _)=_
  rw [dx,dk]; exact (form _).symm

end EmbeddedDisk
end KerrNewmanAdSMOTS.LatitudePatch
