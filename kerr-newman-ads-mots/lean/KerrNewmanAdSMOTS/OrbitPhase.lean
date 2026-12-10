module
public import KerrNewmanAdSMOTS.RegularFields
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.UnitInterval

/-! A smooth complex observable of angular frequency one can be chosen
nonzero at any given regular orbit by averaging a bump about that orbit. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Filter Set Function Topology MeasureTheory AxialSphere RotationAtlas Complex Real
open PoleTensors (Plane)
open scoped Topology ContDiff

def phase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I))

theorem phase_zero : phase 0=1 := by simp [phase]
theorem phase_add (s t : ℝ) : phase (s+t)=phase s*phase t := by simp [phase,add_mul,Complex.exp_add]
theorem phase_int (j : ℤ) : phase j=1 := by
  unfold phase; push_cast; rw [Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
theorem phase_smooth : ContDiff ℝ ∞ phase := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
theorem phase_norm (t : ℝ) : ‖phase t‖=1 := by
  rw [phase,Complex.norm_exp]; simp

structure Mode (A : SmoothAction) where
  fn : Sphere → ℂ
  smooth : ∀ a ha, ContDiff ℝ ∞ (fn ∘ embed a ha)
  equivariant : ∀ t x, fn (A.act t x)=phase t*fn x

namespace Mode
variable {A : SmoothAction}

theorem continuous (v : Mode A) : Continuous v.fn := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have atChart (a : ℝ) (ha : a^2=1) (p : Plane) (rep : embed a ha p=x) : ContinuousAt v.fn x := by
    rw [← rep]; change Tendsto v.fn _ _
    rw [← (CircleIsometry.open_chart a ha).map_nhds_eq]
    exact (v.smooth a ha).continuous.tendsto p
  rcases covers x with n|s
  · exact atChart 1 (by norm_num) _ (right_inv 1 (by norm_num) x n)
  · exact atChart (-1) (by norm_num) _ (right_inv (-1) (by norm_num) x s)

def average (A : SmoothAction) (g : ℝ × ℂ → ℂ) (smooth : ContDiff ℝ ∞ g) : Mode A where
  fn x := ∫ t in (0:ℝ)..1, phase (-t)*g (A.act t x).val
  smooth a ha := by
    let f (x : Plane) (t : ℝ) := phase (-t)*g (A.act t (embed a ha x)).val
    have c : ContDiff ℝ ∞ f.uncurry := (phase_smooth.comp contDiff_snd.neg).mul (smooth.comp (A.ambientRegular _ _))
    have h := ContDiff.parametric_integral (μ:=volume) (n:=⊤) (f:=f) isCompact_Icc
      (Ioc_subset_Icc_self (a:=(0:ℝ)) (b:=1)) (by simp) c
    change ContDiff ℝ ∞ (fun x => ∫ t in (0:ℝ)..1, f x t)
    simpa only [intervalIntegral.integral_of_le zero_le_one] using h
  equivariant s x := by
    let b (t : ℝ) := phase (-t)*g (A.act t x).val
    have per : Periodic b 1 := by
      intro t
      change phase (-(t+1))*g (A.act (t+1) x).val=_
      rw [show -(t+1)= -t+(-1:ℤ) by push_cast; ring,phase_add,phase_int,mul_one,show A.act (t+1) x=A.act t x from A.period x t]
    have eq (t : ℝ) : phase (-t)*g (A.act t (A.act s x)).val=phase s*b (t+s) := by
      unfold b
      rw [← A.add,← mul_assoc,← phase_add,show s+ -(t+s)= -t by ring]
    have same : (∫ t in (0:ℝ)..1, b (t+s))=∫ t in (0:ℝ)..1, b t := by
      rw [intervalIntegral.integral_comp_add_right]
      simpa only [zero_add,add_comm 1 s] using per.intervalIntegral_add_eq s 0
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul,same]

theorem exists_nonzero (A : SmoothAction) (eff : Effective A) {x : Sphere} (hx : x∈A.flow.moving) :
    ∃ v : Mode A, v.fn x≠0 := by
  let bad := (Icc (0:ℝ) 1) ∩ {t : ℝ | (phase (-t)).re≤0}
  let orbit (t : ℝ) := (A.act t x).val
  have co : Continuous orbit := continuous_subtype_val.comp (A.joint.comp (continuous_id.prodMk continuous_const))
  have cp : Continuous (fun t : ℝ => phase (-t)) := phase_smooth.continuous.comp continuous_neg
  have compact : IsCompact bad := isCompact_Icc.inter_right (isClosed_le (Complex.continuous_re.comp cp) continuous_const)
  have disjoint : x.val∉orbit '' bad := by
    rintro ⟨t,ht,et⟩
    obtain ⟨j,hj⟩ := eff t (A.native.regular_stabilizer hx (Subtype.ext et))
    have h : phase (-t)=1 := by rw [← hj,← Int.cast_neg,phase_int]
    have le := ht.2
    change (phase (-t)).re≤0 at le; rw [h] at le; norm_num at le
  obtain ⟨d,hd,away⟩ := Metric.mem_nhds_iff.mp ((compact.image co).isClosed.isOpen_compl.mem_nhds disjoint)
  let b : ContDiffBump x.val := ⟨d/2,d,by positivity,by linarith⟩
  let g (p : ℝ × ℂ) : ℂ := (b p:ℝ)
  have gs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨average A g gs,?_⟩
  let f (t : ℝ) := phase (-t)*g (orbit t)
  have cf : Continuous f := cp.mul (gs.continuous.comp co)
  have nonneg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤(f t).re := by
    change 0≤(phase (-t)*(b (orbit t):ℝ)).re
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    by_cases pos : 0≤(phase (-t)).re
    · exact mul_nonneg pos b.nonneg
    · have mem : orbit t ∈ orbit '' bad := ⟨t,⟨ht,le_of_not_ge pos⟩,rfl⟩
      have dist : d≤dist (orbit t) x.val := le_of_not_gt (fun h => away (Metric.mem_ball.mpr h) mem)
      rw [b.zero_of_le_dist dist,mul_zero]
  have start : 0<(f 0).re := by
    have one : b x.val=1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [f,g,orbit,A.identity,one,phase_zero]
  have integral := intervalIntegral.integral_pos zero_lt_one (Complex.continuous_re.comp cf).continuousOn
    (fun t ht => nonneg t (Ioc_subset_Icc_self ht)) ⟨0,⟨le_rfl,zero_le_one⟩,start⟩
  have re : Complex.re (∫ t in (0:ℝ)..1, f t)=∫ t in (0:ℝ)..1, (f t).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (cf.intervalIntegrable (μ:=volume) 0 1)).symm
  exact fun zero => by
    change (∫ t in (0:ℝ)..1, f t)=0 at zero
    have strict : 0<(∫ t in (0:ℝ)..1, f t).re := re ▸ integral
    rw [zero] at strict; exact (lt_irrefl _ strict)

end Mode
end KerrNewmanAdSMOTS.SphereOrbits
