module
public import KerrNewmanAdSMOTS.PoleArea

/-! Differential regularity of the normalized angular coordinate on the sphere. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Filter Set Function Topology AxialSphere RotationAtlas Complex Real AreaAction ActionMetric
open PoleTensors (Plane ex ey)
open scoped Topology ContDiff

namespace RotationCoordinate
variable {A : SmoothAction} {H : Sphere → ℝ} (R : RotationCoordinate A H)

def z (x : Sphere) := (R.equiv x).val.1
def w (x : Sphere) := (R.equiv x).val.2

theorem height_smooth (h : A.Potential H) (m : A.SmoothMetric) (a : ℝ) (ha : a^2=1) :
    ContDiff ℝ ∞ (R.z ∘ embed a ha) := by
  have ch : ContDiff ℝ ∞ (H ∘ embed a ha) := by
    rcases sq_eq_one_iff.mp ha with rfl|eq
    · exact (A.potential_smooth h m).1
    · subst a; exact (A.potential_smooth h m).2
  have eq : R.z ∘ embed a ha = fun p => 2*(H (embed a ha p)-R.lower)/(R.upper-R.lower)-1 :=
    funext fun _ => R.height_eq _
  rw [eq]; exact ((contDiff_const.mul (ch.sub contDiff_const)).div_const _).sub contDiff_const

theorem regular_iff (x : Sphere) : x∈A.flow.moving ↔ R.w x≠0 := by
  constructor
  · rintro ⟨t,ne⟩ zero
    apply ne; apply R.equiv.injective
    change R.equiv (A.act t x)=_; rw [R.rotation_eq]; apply Subtype.ext; refine Prod.ext ?_ ?_
    · rfl
    · change (timeRotation t : ℂ)*R.w x=R.w x; rw [zero,mul_zero]
  · intro ne
    obtain ⟨t,et⟩ := all_rotations (-1)
    refine ⟨t,fun eq => ?_⟩
    have act := congrArg (fun s : Sphere => s.val.2) ((R.rotation_eq t x).symm.trans (congrArg R.equiv eq))
    rw [et] at act
    change (-1:ℂ)*R.w x=R.w x at act
    exact ne (by linear_combination -(1/2:ℂ)*act)

private theorem native_norm (v : Mode A) (a : ℝ) (ha : a^2=1) (p : Plane) :
    sqrad (v.planar a ha p)=‖v.fn (embed a ha p)‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  change (v.fn _).re^2+(v.fn _).im^2=_; ring

/-- At a fixed point the apparent division by the modulus of the angular
mode cancels smoothly. The remaining positive factor is nonzero at the pole. -/
theorem polar_longitude (h : A.Potential H) (m : A.SmoothMetric) (v : Mode A) (uses : R.Uses v)
    (a : ℝ) (ha : a^2=1) (p : Plane) (zero : v.fn (embed a ha p)=0)
    (inj : Injective (fderiv ℝ (v.fn ∘ embed a ha) p)) :
    ∃ B : Plane → ℝ, ContDiffAt ℝ ∞ B p ∧ 0<B p ∧
      R.w ∘ embed a ha =ᶠ[𝓝 p] fun u => (B u:ℂ)*v.fn (embed a ha u) := by
  let e := embed a ha
  let Z := R.z ∘ e
  let f := v.fn ∘ e
  have wz : R.w (e p)=0 := by rw [w,uses,zero,mul_zero]
  have unit (q : Plane) : (Z q)^2+‖R.w (e q)‖^2=1 := (R.equiv (e q)).property
  have zp : (Z p)^2=1 := by simpa only [wz,norm_zero,zero_pow (by decide : 2≠0),add_zero] using unit p
  have zn : Z p≠0 := fun eq => by rw [eq] at zp; norm_num at zp
  obtain ⟨b,bs,bn,vals⟩ := v.quadratic h m a ha p zero inj
  let d := R.upper-R.lower
  have dp : 0<d := sub_pos.mpr R.increasing
  let k (q : Plane) := (2/d)*b q*(-Z q-Z p)
  have ks : ContDiffAt ℝ ∞ k p := (contDiffAt_const.mul bs).mul ((R.height_smooth h m a ha).contDiffAt.neg.sub contDiffAt_const)
  have kn : k p≠0 := mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) dp.ne') bn) (by intro eq; apply zn; linarith)
  have fact : ∀ᶠ q in 𝓝 p, 1-(Z q)^2=‖f q‖^2*k q := by
    filter_upwards [vals] with q vq
    rw [native_norm] at vq
    have diff : Z q-Z p=(2/d)*(H (e q)-H (e p)) := by
      change (R.equiv _).val.1-(R.equiv _).val.1=_
      rw [R.height_eq,R.height_eq]; dsimp [d]; ring
    change H (e q)-H (e p)=‖f q‖^2*b q at vq
    rw [vq] at diff
    change 1-(Z q)^2=‖f q‖^2*((2/d)*b q*(-Z q-Z p))
    linear_combination -(Z q+Z p)*diff - zp
  have kp : 0<k p := by
    by_contra! nonpos
    have neg := lt_of_le_of_ne nonpos kn
    have loc : f =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [fact,ks.continuousAt.eventually_lt_const neg] with q eq lt
      by_contra nz
      have bad := mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr nz)) lt
      nlinarith only [unit q,eq,bad,sq_nonneg ‖R.w (e q)‖]
    have dn : fderiv ℝ f p=0 := loc.fderiv_eq.trans (fderiv_const_apply _)
    have impossible : ex=0 := inj (by change fderiv ℝ f p ex=fderiv ℝ f p 0; rw [dn]; rfl)
    simp [ex] at impossible
  refine ⟨fun q => sqrt (k q),ks.sqrt kp.ne',sqrt_pos.mpr kp,?_⟩
  filter_upwards [fact,ks.continuousAt.eventually_const_lt kp] with q eq pos
  change (R.equiv (e q)).val.2=(sqrt (k q):ℂ)*f q
  rw [uses]; change ((sqrt (1-(Z q)^2)/‖f q‖ : ℝ):ℂ)*f q=_
  by_cases fz : f q=0
  · rw [fz,mul_zero,mul_zero]
  · rw [eq,sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr fz)]

theorem regular_longitude (h : A.Potential H) (m : A.SmoothMetric) (v : Mode A) (uses : R.Uses v)
    (reg : ∀ x∈A.flow.moving, v.fn x≠0) (a : ℝ) (ha : a^2=1) (p : Plane) (move : embed a ha p∈A.flow.moving) :
    ContDiffAt ℝ ∞ (R.w ∘ embed a ha) p := by
  let e := embed a ha
  have nz := reg _ move
  have zn : 0<1-(R.z (e p))^2 := by
    have s := (R.equiv (e p)).property
    change (R.z (e p))^2+‖R.w (e p)‖^2=1 at s
    linarith [sq_pos_of_pos (norm_pos_iff.mpr ((R.regular_iff _).mp move))]
  have zS := (R.height_smooth h m a ha).contDiffAt (x:=p)
  have fS := (v.smooth a ha).contDiffAt (x:=p)
  have rs := (contDiffAt_const.sub (zS.pow 2)).sqrt zn.ne'
  have scalar := rs.div (fS.norm ℝ nz) (norm_ne_zero_iff.mpr nz)
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p scalar).mul fS).congr_of_eventuallyEq
    (Eventually.of_forall fun q => uses (e q))

end RotationCoordinate
end KerrNewmanAdSMOTS.SphereOrbits
