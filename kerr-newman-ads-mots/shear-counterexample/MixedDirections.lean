import TimeRegularity
import LocalMixed

noncomputable section
namespace Treelabs.Directions
open Metric Filter Treelabs.TimeChart Treelabs.TimeEvolution Treelabs.EvolutionProgram
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def diff (v : E) (f : E → ℂ) (x : E) := fderiv ℂ f x v

theorem analytic_diff (v : E) {f : E → ℂ} {x} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (diff v f) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv

theorem mixed (v w : E) {f : E → ℂ} {x} (h : AnalyticAt ℂ f x) :
    diff v (diff w f) x = diff w (diff v f) x := by
  have eval (a b : E) : diff a (diff b f) x = fderiv ℂ (fderiv ℂ f) x a b :=
    congrArg (fun L : E →L[ℂ] ℂ => L a)
      (((ContinuousLinearMap.apply ℂ ℂ b).hasFDerivAt.comp x h.fderiv.differentiableAt.hasFDerivAt).fderiv)
  rw [eval,eval]
  have hh := h.contDiffAt.iteratedFDeriv_comp_perm ![w,v] (Equiv.swap (0:Fin 2) 1)
  simpa [iteratedFDeriv_two_apply] using hh

theorem congr_diff (v : E) {f g : E → ℂ} {x} (he : f =ᶠ[𝓝 x] g) :
    diff v f =ᶠ[𝓝 x] diff v g := by
  filter_upwards [he.eventuallyEq_nhds] with p hp
  exact congrArg (fun L : E →L[ℂ] ℂ => L v) hp.fderiv_eq

abbrev Event := ℂ × Point
abbrev Scalar := Event → ℂ
def dt : Event := (1,0)
def sp (a : Axis) : Event := (0,axis a)
def time := diff dt
def space (a : Axis) := diff (sp a)

theorem time_line {f : Scalar} (p : Event) (h : AnalyticAt ℂ f p) :
    HasDerivAt (fun s => f (s,p.2)) (time f p) p.1 := by
  have line : HasDerivAt (fun s : ℂ => (s,p.2)) dt p.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 line

theorem space_line {f : Scalar} (p : Event) (a : Axis) (h : AnalyticAt ℂ f p) :
    space a f p = D a (fun z => f (p.1,z)) p.2 := by
  have line : HasFDerivAt (fun z : Point => (p.1,z)) (ContinuousLinearMap.inr ℂ ℂ Point) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he := (h.differentiableAt.hasFDerivAt.comp p.2 line).fderiv
  exact (congrArg (fun L : Point →L[ℂ] ℂ => L (axis a)) he).symm

/-- A vanishing time derivative as a germ gives equality to the initial
slice throughout a common open four-dimensional neighborhood. -/
theorem constant_time {f : Scalar} (h : AnalyticAt ℂ f 0) (dh : time f =ᶠ[𝓝 0] 0) :
    f =ᶠ[𝓝 0] (fun p => f (0,p.2)) := by
  obtain ⟨R,hR,hall⟩ := Metric.mem_nhds_iff.mp (h.eventually_analyticAt.and dh)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR : (0:Event) ∈ ball 0 R)] with p hp
  have hz : ‖p.2‖ < R := (norm_snd_le p).trans_lt (by simpa using hp)
  have ht : p.1 ∈ ball (0:ℂ) R := by simpa using (norm_fst_le p).trans_lt (by simpa using hp : ‖p‖ < R)
  have hd (s : ℂ) (hs : s ∈ ball 0 R) : HasDerivAt (fun t => f (t,p.2)) 0 s := by
    have hpair : (s,p.2) ∈ ball (0:Event) R := by simpa [Prod.norm_def] using
                                                       max_lt (by simpa using hs : ‖s‖ < R) hz
    have hh := hall hpair
    exact (time_line _ hh.1).congr_deriv hh.2
  exact isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) R).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun s hs => (hd s hs).deriv.trans (hasDerivAt_const s (f (0,p.2))).deriv.symm)
    (mem_ball_self hR) rfl ht

theorem solution_equations (Λ : ℝ) (ini : Slot → Field) (hi : ∀ i, AnalyticAt ℂ (ini i) 0) :
    let U := solution Λ ini
    (∀ i z, U i (0,z) = ini i z) ∧
      ∀ᶠ p : Event in 𝓝 0, (∀ i, AnalyticAt ℂ (U i) p) ∧
        ∀ i, time (U i) p = Treelabs.EinsteinEvolution.evaluate (fun j z => U j (p.1,z))
          (Treelabs.EinsteinEvolution.rhs Λ i) p.2 := by
  let U := solution Λ ini
  obtain ⟨r,hr,ε,hε,u,hu,h0,hd⟩ := Treelabs.EinsteinEvolution.reduced_time_development Λ ini hi
  subst u
  refine ⟨?_,?_⟩
  · intro i z; simp [solution,total,zero_pow_eq,series,formal]
  have ha := Filter.eventually_all.mpr fun i => (joint_time_analytic Λ ini hi i).eventually_analyticAt
  filter_upwards [ha,isOpen_ball.mem_nhds (mem_ball_self (lt_min hr hε) : (0:Event) ∈ ball 0 (min r ε))]
    with p hp hB
  refine ⟨hp,fun i => ?_⟩
  have hn : ‖p‖ < min r ε := by simpa using hB
  exact (time_line p (hp i)).unique (hd p.1 ((norm_fst_le p).trans_lt (hn.trans_le (min_le_right ..))) i
    p.2 ((norm_snd_le p).trans_lt (hn.trans_le (min_le_left ..))))
end Treelabs.Directions
