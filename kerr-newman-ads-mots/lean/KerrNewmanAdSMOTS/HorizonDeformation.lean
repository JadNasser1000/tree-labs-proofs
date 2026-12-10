module
public import KerrNewmanAdSMOTS.FrameVariation
/-! A stable deformation of sphere data implies the physical inequality.
The orthonormal gradient, connection, covector and divergence are built
from the unnormalized metric on the open cylinder. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereHorizon.Data
open Set Filter Real FrameVariation
open scoped Topology ContDiff

variable (D : Data)
def rho (t : ℝ) := sqrt (D.orbit t)
def unitRadial (t : ℝ) := D.rho t/D.density t
def connection (t : ℝ) := deriv D.rho t/D.density t

theorem orbit_pos {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : 0<D.orbit t := by
  apply mul_pos _ (D.raw.posH t (Ioo_subset_Icc_self ht))
  nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith [ht.1])]
theorem density_pos {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : 0<D.density t := sqrt_pos.mpr (D.raw.posDet t ht)

private theorem germ {f g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1)
    (h : ∀ z ∈ Ioo (-1:ℝ) 1, f z=g z) : f =ᶠ[𝓝 t] g :=
  Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun z hz => h z hz)

theorem unit_square {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    (D.unitRadial t)^2=D.conductivity t/D.density t := by
  rw [unitRadial,div_pow,rho,sq_sqrt (D.orbit_pos ht).le,conductivity]; ring

/-- Divergence in the two orthonormal directions. The meridian derivative is
unitRadial times d/dt; the connection on parallel circles is ρ'/density. -/
theorem divergence_frame {u : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1)
    (hu : DifferentiableAt ℝ u t) :
    D.unitRadial t*deriv (fun z => D.unitRadial z*u z) t+
    D.connection t*(D.unitRadial t*u t) =
    deriv (fun z => D.conductivity z*u z) t/D.density t := by
  have hop : DifferentiableAt ℝ D.orbit t := ((contDiff_const.sub (contDiff_id.pow 2)).mul
    D.raw.smoothH).differentiable (by decide) t
  have rh := hop.sqrt (D.orbit_pos ht).ne'
  have hd : DifferentiableAt ℝ D.density t :=
    (((D.raw.smoothE.mul D.raw.smoothH).sub (((contDiff_const.sub (contDiff_id.pow 2)).pow 2).mul
      (D.raw.smoothC.pow 2))).differentiable (by decide) t).sqrt (D.raw.posDet t (Ioo_subset_Icc_self ht)).ne'
  have p := (D.density_pos (Ioo_subset_Icc_self ht)).ne'
  have rh' : DifferentiableAt ℝ D.rho t := rh
  have unit : DifferentiableAt ℝ D.unitRadial t := rh'.div hd p
  have eq := germ (f:=fun z => D.conductivity z*u z) (g:=fun z => D.rho z*(D.unitRadial z*u z))
    ht (fun z hz => by
      unfold conductivity unitRadial; rw [← sq_sqrt (D.orbit_pos hz).le]; unfold rho; ring)
  have prod := (rh'.hasDerivAt.mul (unit.mul hu).hasDerivAt).deriv
  rw [eq.deriv_eq]
  change _=deriv (D.rho*(D.unitRadial*u)) t/D.density t
  rw [prod]; change D.unitRadial t*deriv (D.unitRadial*u) t+_=_
  simp only [Pi.mul_apply]
  unfold connection unitRadial; ring

/-- The freely supplied data are the two null second forms, the ambient
curvature and the boost derivative of the outgoing normal. -/
def frameAt (speed : Scalar) (t : ℝ) (out incoming : Form) (R : Curvature) (boost : ℝ) : Frame where
  speed := speed.rep t
  sx := D.unitRadial t*deriv speed.rep t
  sy := 0
  hess := ⟨D.unitRadial t*deriv (fun z => D.unitRadial z*deriv speed.rep z) t,0,
    D.connection t*(D.unitRadial t*deriv speed.rep t)⟩
  wx := D.unitRadial t*D.horizontal t
  wy := (1-t^2)*D.B t/D.rho t
  dwx := D.unitRadial t*deriv (fun z => D.unitRadial z*D.horizontal z) t
  dwy := D.connection t*(D.unitRadial t*D.horizontal t)
  out := out
  incoming := incoming
  curvature := R
  boost := boost

/-- Actual metric and second-form curves of the cut, together with the
MOTS, Gauss and contracted Einstein equations in the physical frame. -/
structure Realization (speed : Scalar) (t : ℝ) where
  out : Form
  incoming : Form
  R : Curvature
  boost : ℝ
  cut : (D.frameAt speed t out incoming R boost).Cut
  mots : out.trace=0
  gauss : (D.frameAt speed t out incoming R boost).gauss = -deriv D.slope t/D.density t
  einstein : ∃ u v w z, R.einstein=D.Λ+HorizonFrame.stressKL
    (HorizonFrame.field (D.electric.rep t) (D.magnetic.rep t) u v w z)+D.matter.rep t

theorem deformation_variation (speed : Scalar) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (G : D.Realization speed t) :
    HasDerivAt G.cut.expansion (D.intrinsic speed t) 0 := by
  let F := D.frameAt speed t G.out G.incoming G.R G.boost
  have dψ : ContDiff ℝ 1 (deriv speed.rep) := speed.reg.deriv'
  have dh : DifferentiableAt ℝ D.horizontal t := by
    have eq := germ (f:=D.horizontal) (g:=D.fields.horizontal) ht
      (fun z hz => (D.tensor_eq (Ioo_subset_Icc_self hz)).2.1)
    exact (D.fields.horizontal_smooth.differentiable (by decide) t).congr_of_eventuallyEq eq
  have lap : F.hess.trace = deriv (fun z => D.conductivity z*deriv speed.rep z) t/D.density t :=
    D.divergence_frame ht (dψ.differentiable (by decide) t)
  have div : F.dwx+F.dwy=deriv (fun z => D.conductivity z*D.horizontal z) t/D.density t :=
    D.divergence_frame ht dh
  have axial : F.wy^2 = (1-t^2)*D.B t^2/D.raw.H t := by
    change ((1-t^2)*D.B t/D.rho t)^2=_
    rw [div_pow,rho,sq_sqrt (D.orbit_pos ht).le,orbit]
    have z : 0<1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith [ht.1])]
    field_simp [z.ne',(D.raw.posH t (Ioo_subset_Icc_self ht)).ne']
  obtain ⟨u,v,w,z,he⟩ := G.einstein
  rw [HorizonFrame.maxwell_normal] at he
  have calcVar := Frame.first_variation F G.cut G.mots
  change HasDerivAt _ (-F.hess.trace+2*(F.wx*F.sx+F.wy*F.sy)+
    (F.gauss-F.wx^2-F.wy^2+(F.dwx+F.dwy)-F.curvature.einstein)*F.speed) 0 at calcVar
  rw [lap,div,axial,show F.gauss=_ from G.gauss,show F.curvature.einstein=_ from he] at calcVar
  convert calcVar using 1
  unfold intrinsic
  change _= -(_/_)+2*((D.unitRadial t*D.horizontal t)*(D.unitRadial t*deriv speed.rep t)+_*0)+
    (_-(D.unitRadial t*D.horizontal t)^2-_+_-_)*speed.rep t
  rw [mul_pow,show (D.unitRadial t*D.horizontal t)*(D.unitRadial t*deriv speed.rep t)=
    (D.unitRadial t)^2*D.horizontal t*deriv speed.rep t by ring,D.unit_square ht]
  ring

/-- The stability hypothesis is nonnegative variation of the actual trace
on the deformed cuts. -/
theorem deformation_bound (speed : Scalar) (pos : ∀ p, 0<speed.fn p)
    (stable : ∀ t ∈ Ioo (-1:ℝ) 1, ∃ G : D.Realization speed t, 0 ≤ deriv G.cut.expansion 0)
    (hΛ : D.Λ*D.area<4*π) :
    let Q2 := (D.charge D.electric.rep)^2+(D.charge D.magnetic.rep)^2
    (8*π*D.spin)^2+(4*π*Q2)^2 ≤ D.area^2*(1-D.Λ*D.area/(4*π))*
      (1-D.Λ*D.area/(12*π))-(2/3:ℝ)*D.Λ*D.area^2*Q2 := by
  apply D.surface_bound speed pos _ hΛ
  intro t ht
  obtain ⟨G,h⟩ := stable t ht
  rwa [← (D.deformation_variation speed ht G).deriv]

end KerrNewmanAdSMOTS.SphereHorizon.Data
