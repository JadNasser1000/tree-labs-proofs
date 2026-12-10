module
public import KerrNewmanAdSMOTS.RotationCoordinate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! The area potential has a smooth nondegenerate quadratic factor in the
longitude chart at an axis. The proof integrates the native area density. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Filter Set Function Topology MeasureTheory AxialSphere RotationAtlas Complex Real AreaAction ActionMetric
open PoleTensors (Plane ex ey)
open scoped Topology ContDiff
variable {A : SmoothAction}

def sqrad (x : Plane) : ℝ := x.1^2+x.2^2
def dot (x : Plane) : Plane →L[ℝ] ℝ := x.1 • fstL + x.2 • sndL
def spinVector (x : Plane) : Plane := (-2*π*x.2,2*π*x.1)

private theorem shrink {ε : ℝ} {x : Plane} (hx : x∈Metric.ball 0 ε) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    t • x∈Metric.ball 0 ε := by
  rw [Metric.mem_ball,dist_zero_right] at *
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx

/-- Integrating a radial gradient retains every order of regularity at the origin. -/
theorem radial_primitive {f k : Plane → ℝ} {ε : ℝ}
    (reg : ContDiffOn ℝ ∞ k (Metric.ball 0 ε))
    (grad : ∀ x∈Metric.ball 0 ε, HasFDerivAt f (k x • dot x) x) :
    ∃ b : Plane → ℝ, ContDiffOn ℝ ∞ b (Metric.ball 0 ε) ∧ b 0=k 0/2 ∧
      ∀ x∈Metric.ball 0 ε, f x-f 0=sqrad x*b x := by
  let b (x : Plane) := ∫ t in (0:ℝ)..1, t*k (t • x)
  let F (x : Plane) (t : ℝ) := t*k (t • x)
  have comp : ContDiffOn ℝ ∞ F.uncurry (Metric.ball 0 ε ×ˢ Icc (0:ℝ) 1) :=
    contDiffOn_snd.mul (reg.comp (contDiff_snd.smul contDiff_fst).contDiffOn (fun _ m => shrink m.1 m.2))
  have c := comp.parametric_integral (μ:=volume) Metric.isOpen_ball isCompact_Icc Ioc_subset_Icc_self (by simp)
  refine ⟨b,?_,?_,?_⟩
  · simpa only [b,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] using c
  · simp [b,intervalIntegral.integral_mul_const,integral_id]; ring
  · intro x hx
    have path (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
        HasDerivAt (fun s : ℝ => f (s • x)) (sqrad x*(t*k (t • x))) t := by
      have d := (grad _ (shrink hx ht)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
      apply d.congr_deriv
      simp only [one_smul]
      change k (t • x)*((t*x.1)*x.1+(t*x.2)*x.2)=(x.1^2+x.2^2)*(t*k (t • x))
      ring
    have cf : ContinuousOn (fun t : ℝ => sqrad x*(t*k (t • x))) (Icc 0 1) :=
      continuousOn_const.mul (continuousOn_id.mul (reg.continuousOn.comp
        (continuous_id.smul continuous_const).continuousOn (fun _ ht => shrink hx ht)))
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=(0:ℝ)) (b:=1) (fun t ht => path t (by simpa using ht))
      (cf.intervalIntegrable_of_Icc (by norm_num))
    simpa [b,intervalIntegral.integral_const_mul] using ft.symm

def Mode.planar (v : Mode A) (a : ℝ) (ha : a^2=1) : Plane → Plane :=
  Complex.equivRealProdCLM ∘ v.fn ∘ embed a ha

theorem Mode.planar_smooth (v : Mode A) (a : ℝ) (ha : a^2=1) :
    ContDiff ℝ ∞ (v.planar a ha) := Complex.equivRealProdCLM.contDiff.comp (v.smooth a ha)

theorem Mode.velocity (v : Mode A) (a : ℝ) (ha : a^2=1) (p : Plane) :
    fderiv ℝ (v.planar a ha) p (jac (localAction A.act a ha) (0,p) tick)=spinVector (v.planar a ha p) := by
  let g := v.planar a ha
  have flow := ((A.regular a ha p).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 (Chart.time_derivative p)
  have der := ((v.planar_smooth a ha).differentiable (by simp) p).hasFDerivAt
  have at0 : (localAction A.act a ha ∘ timeLine p) 0=p := A.initial a ha p
  have left := (at0.symm ▸ der : HasFDerivAt g (fderiv ℝ g p) ((localAction A.act a ha ∘ timeLine p) 0)).comp_hasDerivAt 0 flow
  have dphase : HasDerivAt phase (2*π*I) 0 := by
    have dc : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    apply ((dc.mul_const (2*(π:ℂ)*I)).cexp).congr_deriv
    simp
  let w := v.fn (embed a ha p)
  have dr := Complex.equivRealProdCLM.hasFDerivAt.comp_hasDerivAt 0 (dphase.mul_const w)
  have eq : g ∘ localAction A.act a ha ∘ timeLine p =ᶠ[𝓝 0]
      fun t => Complex.equivRealProdCLM (phase t*w) :=
    (A.germ a ha p).mono fun t ht => congrArg Complex.equivRealProdCLM ((congrArg v.fn ht).trans (v.equivariant t _))
  have same := left.unique (dr.congr_of_eventuallyEq eq)
  apply same.trans
  change ((2*↑π*I*w).re,(2*↑π*I*w).im)=(-2*π*w.im,2*π*w.re)
  apply Prod.ext <;> simp [Complex.mul_re,Complex.mul_im]

def signedDensity (A : SmoothAction) (a : ℝ) (p : Plane) :=
  if a=1 then density (A.plus.q p) else -density (A.minus.q p)

theorem density_regular (A : SmoothAction) (m : A.SmoothMetric) (a : ℝ) :
    ContDiff ℝ ∞ (signedDensity A a) ∧ ∀ p, signedDensity A a p≠0 := by
  have disk (D : Disk) (c : ContDiff ℝ ∞ D.q) : ContDiff ℝ ∞ (fun p => density (D.q p)) := by
    have e (u w : Plane) := (c.clm_apply (contDiff_const (c:=u))).clm_apply (contDiff_const (c:=w))
    exact (((e ex ex).mul (e ey ey)).sub ((e ex ey).mul (e ey ex))).sqrt (fun p => (D.determinant_pos p).ne')
  unfold signedDensity
  by_cases ha : a=1
  · simpa only [ite_eq_left ha,density] using And.intro (disk A.plus m.1)
      (fun p => (Real.sqrt_pos.mpr (A.plus.determinant_pos p)).ne')
  · simpa only [ite_eq_right ha,neg_ne_zero,density] using And.intro (disk A.minus m.2).neg
      (fun p => (Real.sqrt_pos.mpr (A.minus.determinant_pos p)).ne')

theorem potential_derivative {H : Sphere → ℝ} (h : A.Potential H) (a : ℝ) (ha : a^2=1) (p : Plane) :
    HasFDerivAt (H ∘ embed a ha)
      (signedDensity A a p • wedge (jac (localAction A.act a ha) (0,p) tick)) p := by
  rcases sq_eq_one_iff.mp ha with rfl|eq
  · simp only [signedDensity,ite_true]; exact h.2.1 p
  · subst a
    simp only [signedDensity,show (-1:ℝ)≠1 by norm_num,ite_false]
    apply (h.2.2.1 p).congr_fderiv
    apply ContinuousLinearMap.ext; intro u
    change -(density (A.minus.q p)*wedge (jac (localAction A.act (-1) ha) (0,p) tick) u)=(-density (A.minus.q p))*wedge _ u
    ring

private theorem nonzero_orientation (E : Plane ≃L[ℝ] Plane) : orientation E.toContinuousLinearMap≠0 := by
  have h := signed_wedge E.toContinuousLinearMap (E.symm ex) (E.symm ey)
  rw [ContinuousLinearEquiv.coe_coe,E.apply_symm_apply,E.apply_symm_apply] at h
  intro eq
  simp [eq,wedge_eval,ex,ey] at h

/-- In a native pole chart the difference from the critical height is the
squared modulus of the mode times a smooth, nonzero factor. -/
theorem Mode.quadratic (v : Mode A) {H : Sphere → ℝ} (h : A.Potential H) (m : A.SmoothMetric)
    (a : ℝ) (ha : a^2=1) (p : Plane) (z0 : v.fn (embed a ha p)=0)
    (inj : Injective (fderiv ℝ (v.fn ∘ embed a ha) p)) :
    ∃ b : Plane → ℝ, ContDiffAt ℝ ∞ b p ∧ b p≠0 ∧
      (fun q => H (embed a ha q)-H (embed a ha p)) =ᶠ[𝓝 p] fun q => sqrad (v.planar a ha q)*b q := by
  let g := v.planar a ha
  let s := H ∘ embed a ha
  have gs := v.planar_smooth a ha
  have gz : g p=0 := by change equivRealProdCLM (v.fn (embed a ha p))=0; rw [z0,map_zero]
  have di := Complex.equivRealProdCLM.hasFDerivAt.comp p ((v.smooth a ha).differentiable (by simp) p).hasFDerivAt
  have gi : Injective (fderiv ℝ g p) := by
    rw [show fderiv ℝ g p=_ from di.fderiv]; exact Complex.equivRealProdCLM.injective.comp inj
  let E := ((fderiv ℝ g p).toLinearMap.linearEquivOfInjective gi rfl).toContinuousLinearEquiv
  have der : HasFDerivAt g (E : Plane →L[ℝ] Plane) p := (gs.differentiable (by simp) p).hasFDerivAt
  let c := (gs.contDiffAt (x:=p)).toOpenPartialHomeomorph g der (by simp)
  have cp : p∈c.source := gs.contDiffAt.mem_toOpenPartialHomeomorph_source der (by simp)
  have ct : (0:Plane)∈c.target := gz ▸ c.map_source cp
  have back : c.symm 0=p := gz ▸ c.left_inv cp
  have ctend : Tendsto c.symm (𝓝 0) (𝓝 p) := back ▸ c.continuousAt_symm ct
  have openJet : ∀ᶠ q in 𝓝 p, (fderiv ℝ g q).IsInvertible :=
    ((gs.fderiv_right (m:=∞) (by simp)).continuous.tendsto p).eventually
      ((show (fderiv ℝ g p).IsInvertible from ⟨E,rfl⟩).eventually_nhds)
  obtain ⟨ε,ep,good⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds ct) (ctend.eventually openJet))
  let J (z : Plane) := fderiv ℝ (c.symm : Plane → Plane) z
  have localInv (z : Plane) (hz : z∈Metric.ball 0 ε) :
      ContDiffAt ℝ ∞ (c.symm : Plane → Plane) z ∧ (J z).IsInvertible ∧
        J z (spinVector z)=jac (localAction A.act a ha) (0,c.symm z) tick := by
    obtain ⟨tz,U,eu⟩ := good hz
    have d : HasFDerivAt g (U : Plane →L[ℝ] Plane) (c.symm z) := eu ▸ (gs.differentiable (by simp) _).hasFDerivAt
    have inv := c.hasFDerivAt_symm tz d
    have eq : g (c.symm z)=z := c.right_inv tz
    have vel := v.velocity a ha (c.symm z)
    change fderiv ℝ g _ _=spinVector (g (c.symm z)) at vel
    rw [← eu,eq] at vel
    refine ⟨c.contDiffAt_symm tz d gs.contDiffAt,⟨U.symm,inv.fderiv.symm⟩,?_⟩
    change fderiv ℝ (c.symm : Plane → Plane) z _=_
    rw [inv.fderiv,← vel]; exact U.symm_apply_apply _
  let k (z : Plane) := -2*π*signedDensity A a (c.symm z)*orientation (J z)
  have smooth : ContDiffOn ℝ ∞ k (Metric.ball 0 ε) := by
    intro z hz
    have cs := (localInv z hz).1
    have j := cs.fderiv_right (m:=∞) (by simp)
    have o : ContDiffAt ℝ ∞ (fun u => orientation (J u)) z :=
      (wedge.contDiff.contDiffAt.comp _ (j.clm_apply contDiffAt_const)).clm_apply (j.clm_apply contDiffAt_const)
    exact ((contDiffAt_const.mul ((density_regular A m a).1.contDiffAt.comp z cs)).mul o).contDiffWithinAt
  have grad (z : Plane) (hz : z∈Metric.ball 0 ε) :
      HasFDerivAt (s ∘ c.symm) (k z • dot z) z := by
    obtain ⟨cs,_,vel⟩ := localInv z hz
    have ds := (potential_derivative h a ha (c.symm z)).comp z (cs.differentiableAt (by simp)).hasFDerivAt
    apply ds.congr_fderiv
    apply ContinuousLinearMap.ext; intro u
    change signedDensity A a (c.symm z)*wedge _ (J z u)=k z*(_)
    rw [← vel,signed_wedge]
    change _ * (orientation _ * ((-2*π*z.2)*u.2-(2*π*z.1)*u.1))=
      (-2*π*signedDensity A a (c.symm z)*orientation _)*(z.1*u.1+z.2*u.2)
    ring
  obtain ⟨b,bs,b0,values⟩ := radial_primitive smooth grad
  have mem : (0:Plane)∈Metric.ball 0 ε := Metric.mem_ball_self ep
  have hn : b 0≠0 := by
    obtain ⟨U,eq⟩ := (localInv 0 mem).2.1
    rw [b0]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      ((density_regular A m a).2 _)) (eq ▸ nonzero_orientation U)) (by norm_num)
  refine ⟨b ∘ g,(gz.symm ▸ bs.contDiffAt (Metric.isOpen_ball.mem_nhds mem)).comp p gs.contDiffAt,?_,?_⟩
  · simpa only [comp_apply,gz] using hn
  · have tend0 : Tendsto g (𝓝 p) (𝓝 0) := gz ▸ gs.continuous.tendsto p
    have near := tend0.eventually (Metric.isOpen_ball.mem_nhds mem)
    filter_upwards [c.open_source.mem_nhds cp,near] with q hq inBall
    have value := values _ inBall
    change s (c.symm (c q))-s (c.symm 0)=_ at value
    change s q-s p=sqrad (g q)*b (g q)
    simpa only [c.left_inv hq,back] using value

end KerrNewmanAdSMOTS.SphereOrbits
