module
public import KerrNewmanAdSMOTS.GlobalPhase

/-! A global mode of weight one and the intrinsic area potential give an
equivariant homeomorphism with the standard sphere. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Filter Set Function Topology AxialSphere RotationAtlas Complex Real
open scoped Topology ContDiff

def timeRotation (t : ℝ) : Circle := ⟨phase t,mem_sphere_zero_iff_norm.mpr (phase_norm _)⟩

theorem all_rotations (u : Circle) : ∃ t : ℝ, timeRotation t=u := by
  refine ⟨(u:ℂ).arg/(2*π),Circle.ext ?_⟩
  have id := Complex.norm_mul_exp_arg_mul_I (u:ℂ)
  rw [Circle.norm_coe,Complex.ofReal_one,one_mul] at id
  change Complex.exp _=(u:ℂ)
  convert id using 2
  push_cast; field_simp [Real.pi_ne_zero]

theorem integer_rotation {t : ℝ} (eq : phase t=1) : ∃ n : ℤ, (n:ℝ)=t := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp eq
  have nz : (2*(π:ℂ)*I)≠0 := by simp [Real.pi_ne_zero]
  exact ⟨n,by exact_mod_cast (mul_right_cancel₀ nz hn).symm⟩

structure RotationCoordinate (A : SmoothAction) (H : Sphere → ℝ) where
  equiv : Sphere ≃ₜ Sphere
  lower : ℝ
  upper : ℝ
  increasing : lower<upper
  height_eq : ∀ p, (equiv p).val.1=2*(H p-lower)/(upper-lower)-1
  rotation_eq : ∀ t p, equiv (A.act t p)=rotate (timeRotation t) (equiv p)

def RotationCoordinate.Uses {A : SmoothAction} {H : Sphere → ℝ} (R : RotationCoordinate A H) (v : Mode A) :=
  ∀ p, (R.equiv p).val.2=((Real.sqrt (1-(R.equiv p).val.1^2)/‖v.fn p‖ : ℝ):ℂ)*v.fn p

namespace Mode
variable {A : SmoothAction} {H : Sphere → ℝ}

theorem coordinate (h : A.Potential H) (active : ∃ t x, A.act t x≠x) (v : Mode A)
    (regular : ∀ p∈A.flow.moving, v.fn p≠0) : ∃ R : RotationCoordinate A H, R.Uses v := by
  let := SpherePotential.compact_sphere
  obtain ⟨a,b,ab,_,full,inside⟩ := A.native.poles_and_range active h
  let d := H b-H a
  have dp : 0<d := sub_pos.mpr ab
  let z (p : Sphere) := 2*(H p-H a)/d-1
  have cz : Continuous z := (((continuous_const.mul (h.1.sub continuous_const)).div_const _).sub continuous_const)
  have bounds (p : Sphere) : z p∈Icc (-1:ℝ) 1 := by
    have m : H p∈Icc (H a) (H b) := full ▸ mem_range_self p
    have hi : 2*(H p-H a)/d≤2 := (div_le_iff₀ dp).mpr (by dsimp [d]; linarith [m.2])
    exact ⟨by dsimp [z]; linarith [div_nonneg (mul_nonneg (by norm_num : 0≤(2:ℝ)) (sub_nonneg.mpr m.1)) dp.le],
      by dsimp [z]; linarith⟩
  let r (p : Sphere) := Real.sqrt (1-(z p)^2)
  have cr : Continuous r := (continuous_const.sub (cz.pow 2)).sqrt
  have rad (p : Sphere) : (r p)^2=1-(z p)^2 := Real.sq_sqrt (by
    have m := bounds p; nlinarith [mul_nonneg (sub_nonneg.mpr m.2) (show 0≤1+z p by linarith [m.1])])
  have axis (p : Sphere) (zero : v.fn p=0) : r p=0 := by
    have out : p∉A.flow.moving := fun mem => regular p mem zero
    have ex : H p=H a ∨ H p=H b := by
      by_contra! neither
      obtain ⟨lo,hi⟩ := (show H p∈Icc (H a) (H b) from full ▸ mem_range_self p)
      have mem : H p∈H '' A.native.flow.moving := inside.symm ▸ ⟨lt_of_le_of_ne lo neither.1.symm,lt_of_le_of_ne hi neither.2⟩
      obtain ⟨q,hq,e⟩ := mem
      obtain ⟨t,rt⟩ := (A.native.orbit_iff_height active h _ _).mpr e
      exact out (rt ▸ A.flow.moving_invariant t hq)
    rcases ex with eq|eq
    · simp [r,z,eq]
    · simp [r,z,eq,d,ne_of_gt (sub_pos.mpr ab),mul_div_assoc]
      norm_num
  let w (p : Sphere) : ℂ := ((r p/‖v.fn p‖ : ℝ):ℂ)*v.fn p
  have length (p : Sphere) : ‖w p‖=r p := by
    by_cases zero : v.fn p=0
    · simp [w,zero,axis p zero]
    · rw [show ‖w p‖=|r p/‖v.fn p‖| *‖v.fn p‖ by dsimp only [w]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs],
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr zero)]
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun p => by
    by_cases zero : v.fn p=0
    · have wp : w p=0 := norm_eq_zero.mp ((length p).trans (axis p zero))
      rw [ContinuousAt,wp,tendsto_zero_iff_norm_tendsto_zero]
      simpa only [length,← axis p zero] using cr.tendsto p
    · exact (Complex.continuous_ofReal.continuousAt.comp (cr.continuousAt.div v.continuous.norm.continuousAt
        (norm_ne_zero_iff.mpr zero))).mul v.continuous.continuousAt
  let f (p : Sphere) : Sphere := ⟨(z p,w p),by rw [length,rad]; ring⟩
  have eqv (t : ℝ) (p : Sphere) : f (A.act t p)=rotate (timeRotation t) (f p) := by
    have zs : z (A.act t p)=z p := by simp [z,h.2.2.2]
    apply Subtype.ext; apply Prod.ext zs
    change ((r _/‖v.fn _‖ : ℝ):ℂ)*v.fn _=phase t*w p
    simp only [r,zs,v.equivariant,norm_mul,phase_norm,one_mul,w]; ring
  have inj : Injective f := by
    intro p q e
    have eq := congrArg (fun x : Sphere => x.val.1) e
    change 2*(H p-H a)/d-1=2*(H q-H a)/d-1 at eq
    have same : H p=H q := by field_simp [dp.ne'] at eq; linarith
    obtain ⟨t,rfl⟩ := (A.native.orbit_iff_height active h _ _).mpr same
    by_cases fix : r p=0
    · by_contra ne
      have moving : p∈A.flow.moving := ⟨t,fun eq => ne eq.symm⟩
      have m : H p∈Ioo (H a) (H b) := inside ▸ (show H p∈H '' A.native.flow.moving from ⟨p,moving,rfl⟩)
      have zp : -1<z p := by dsimp [z]; linarith [div_pos (mul_pos (by norm_num : 0<(2:ℝ)) (sub_pos.mpr m.1)) dp]
      have zm : z p<1 := by
        have := (div_lt_iff₀ dp).mpr (show 2*(H p-H a)<2*d by dsimp [d]; linarith [m.2]); dsimp [z]; linarith
      have rr := rad p; rw [fix] at rr; nlinarith [mul_pos (sub_pos.mpr zm) (show 0<1+z p by linarith)]
    · have wp : (f p).val.2≠0 := fun zero => fix ((length p).symm.trans (norm_eq_zero.mpr zero))
      have one := (free_away_from_poles (f p) wp _).mp ((eqv t p).symm.trans e.symm)
      obtain ⟨n,rfl⟩ := integer_rotation (congrArg (fun u : Circle => (u:ℂ)) one)
      exact (A.native.integer_time n p).symm
  have sur : Surjective f := by
    intro q
    let s := H a+(q.val.1+1)*d/2
    have qb := (height q).property
    have hs : s∈Icc (H a) (H b) := by
      change -1≤q.val.1 ∧ q.val.1≤1 at qb
      constructor <;> dsimp [s,d] <;> nlinarith [mul_nonneg (show 0≤q.val.1+1 by linarith [qb.1]) dp.le,
        mul_nonneg (sub_nonneg.mpr qb.2) dp.le]
    obtain ⟨p,hp⟩ := (show s∈range H from full.symm ▸ hs)
    have same : height (f p)=height q := by
      apply Subtype.ext; change 2*(H p-H a)/d-1=q.val.1; rw [hp]; dsimp [s]; field_simp [dp.ne']; ring
    obtain ⟨u,eu⟩ := (orbit_iff (f p) q).mpr same
    obtain ⟨t,rfl⟩ := all_rotations u
    exact ⟨A.act t p,(eqv t p).trans eu⟩
  let e := Equiv.ofBijective f ⟨inj,sur⟩
  have ce : Continuous e := (cz.prodMk cw).subtype_mk _
  exact ⟨⟨ce.homeoOfEquivCompactToT2,H a,H b,ab,fun _ => rfl,eqv⟩,fun _ => rfl⟩

end Mode

/-- The coordinate is constructed solely from the native sphere data. -/
theorem SmoothAction.rotation_coordinate (A : SmoothAction) (eff : Effective A) (m : A.SmoothMetric) :
    ∃ H, A.Potential H ∧ ∃ (R : RotationCoordinate A H) (v : Mode A), R.Uses v ∧
      (∀ x∈A.flow.moving, v.fn x≠0) ∧ ∀ x∉A.flow.moving, v.PoleAt x := by
  obtain ⟨H,h⟩ := A.exists_potential
  have active : ∃ t x, A.act t x≠x := by
    by_contra! fixed
    obtain ⟨j,eq⟩ := eff (1/2) (funext (fixed _))
    have two : (2:ℤ)*j=1 := by exact_mod_cast (show (2:ℝ)*(j:ℝ)=1 by linarith)
    omega
  obtain ⟨v,reg,axes⟩ := Mode.global eff h m active
  obtain ⟨R,eq⟩ := v.coordinate h active reg
  exact ⟨H,h,R,v,eq,reg,axes⟩

end KerrNewmanAdSMOTS.SphereOrbits
