module
public import KerrNewmanAdSMOTS.SurfaceFlux

/-! Past-null variation in a moving tangent frame. The expansion being
differentiated is the trace of the outgoing second fundamental form using
the actual varying induced metric. No Gaussian-null ambient chart is used. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.FrameVariation
open Real

/-- R_abcd = g(R(e_a,e_b)e_d,e_c) in a null basis with g_01=-1. -/
structure Curvature where
  r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
  left : ∀ i j k l, r i j k l = -r j i k l
  right : ∀ i j k l, r i j k l = -r i j l k
  exchange : ∀ i j k l, r i j k l=r k l i j

namespace Curvature
variable (R : Curvature)
def ric (i j : Fin 4) := -R.r 0 i 1 j-R.r 1 i 0 j+R.r 2 i 2 j+R.r 3 i 3 j
def einstein := R.ric 0 1+(-R.ric 0 1-R.ric 1 0+R.ric 2 2+R.ric 3 3)/2
theorem ric_symm (i j : Fin 4) : R.ric i j=R.ric j i := by
  unfold ric
  rw [R.exchange 0 i 1 j,R.exchange 1 i 0 j,R.exchange 2 i 2 j,R.exchange 3 i 3 j]; ring

theorem mixed_trace : R.einstein=R.r 2 3 2 3 + R.r 1 2 2 0+R.r 1 3 3 0 := by
  unfold einstein
  rw [R.ric_symm 1 0]
  have h (i : Fin 4) : R.r i i i i=0 := by linarith only [R.left i i i i]
  have ex (i : Fin 4) : R.r 0 i 1 i= -R.r 1 i i 0 := (R.exchange ..).trans (R.right ..)
  have pair : R.r 3 2 3 2=R.r 2 3 2 3 := by rw [R.left 3 2 3 2,R.right 2 3 3 2,neg_neg]
  simp only [ric,ex,R.right 1 2 0 2,R.right 1 3 0 3,h,pair]
  ring

end Curvature

structure Form where
  xx : ℝ
  xy : ℝ
  yy : ℝ
def Form.trace (h : Form) := h.xx+h.yy
def Form.contract (a b : Form) := a.xx*b.xx+2*a.xy*b.xy+a.yy*b.yy
abbrev Vector := Fin 4 → ℝ
def dot (a b : Vector) := -a 0*b 1-a 1*b 0+a 2*b 2+a 3*b 3

/-- The second fundamental forms and tangential covariant derivatives
at the center of an orthonormal tangent frame. k is outgoing, l incoming.
The deformation velocity is -speed*l. -/
structure Frame where
  speed : ℝ
  sx : ℝ
  sy : ℝ
  hess : Form
  wx : ℝ
  wy : ℝ
  dwx : ℝ
  dwy : ℝ
  out : Form
  incoming : Form
  curvature : Curvature
  boost : ℝ

namespace Frame
variable (F : Frame)
def dxK : Vector := ![F.wx,0,F.out.xx,F.out.xy]
def dyK : Vector := ![F.wy,0,F.out.xy,F.out.yy]
def dxW : Vector := ![0,-F.sx+F.speed*F.wx,-F.speed*F.incoming.xx,-F.speed*F.incoming.xy]
def dyW : Vector := ![0,-F.sy+F.speed*F.wy,-F.speed*F.incoming.xy,-F.speed*F.incoming.yy]

/-- Tangential trace of ∇ᵢ∇_W k, using normal orthogonality and the free
multiple of k in ∇_W k. -/
def secondX := -F.hess.xx+F.sx*F.wx+F.speed*F.dwx+F.boost*F.out.xx
def secondY := -F.hess.yy+F.sy*F.wy+F.speed*F.dwy+F.boost*F.out.yy

/-- Gauss contraction. Both second fundamental forms can be arbitrary. -/
def gauss := F.curvature.r 2 3 2 3+F.out.contract F.incoming-F.out.trace*F.incoming.trace

/-- Derivatives of the metric and outgoing form along an actual family
of cuts. The first pair are metric compatibility and commuting parameter
directions. The last pair are the curvature commutator applied to k. -/
structure Cut where
  qxx : ℝ → ℝ
  qxy : ℝ → ℝ
  qyy : ℝ → ℝ
  bxx : ℝ → ℝ
  bxy : ℝ → ℝ
  byy : ℝ → ℝ
  qxx0 : qxx 0=1
  qxy0 : qxy 0=0
  qyy0 : qyy 0=1
  bxx0 : bxx 0=F.out.xx
  bxy0 : bxy 0=F.out.xy
  byy0 : byy 0=F.out.yy
  dqxx : HasDerivAt qxx (2*F.dxW 2) 0
  dqxy : HasDerivAt qxy (F.dxW 3+F.dyW 2) 0
  dqyy : HasDerivAt qyy (2*F.dyW 3) 0
  dbxx : HasDerivAt bxx (-F.speed*F.curvature.r 1 2 2 0+F.secondX+dot F.dxK F.dxW) 0
  dbxy : DifferentiableAt ℝ bxy 0
  dbyy : HasDerivAt byy (-F.speed*F.curvature.r 1 3 3 0+F.secondY+dot F.dyK F.dyW) 0

def Cut.expansion (C : F.Cut) (t : ℝ) :=
  (C.qyy t*C.bxx t-2*C.qxy t*C.bxy t+C.qxx t*C.byy t)/(C.qxx t*C.qyy t-C.qxy t^2)

/-- Differentiate the moving inverse metric as well as the outgoing
second form. The Ricci contraction and Gauss equation cancel the mixed
second-form terms when the outgoing expansion vanishes. -/
theorem first_variation (C : F.Cut) (mots : F.out.trace=0) :
    HasDerivAt C.expansion (-F.hess.trace+2*(F.wx*F.sx+F.wy*F.sy)+
      (F.gauss-F.wx^2-F.wy^2+(F.dwx+F.dwy)-F.curvature.einstein)*F.speed) 0 := by
  have den := (C.dqxx.mul C.dqyy).sub (C.dqxy.pow 2)
  have num := ((C.dqyy.mul C.dbxx).sub ((C.dqxy.const_mul 2).mul C.dbxy.hasDerivAt)).add
    (C.dqxx.mul C.dbyy)
  have nz : C.qxx 0*C.qyy 0-C.qxy 0^2≠0 := by rw [C.qxx0,C.qyy0,C.qxy0]; norm_num
  convert num.div den nz using 1
  · rfl
  · rw [gauss,mots,F.curvature.mixed_trace]
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,C.qxx0,C.qxy0,C.qyy0,
      C.bxx0,C.bxy0,C.byy0,Form.contract,Form.trace,
      secondX,secondY,dot,dxK,dyK,dxW,dyW,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two]
    unfold Form.trace at mots
    dsimp [Matrix.vecHead,Matrix.vecTail]
    linear_combination -F.boost*mots

end Frame

end KerrNewmanAdSMOTS.FrameVariation
