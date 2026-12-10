module
public import KerrNewmanAdSMOTS.AreaAction
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! An area-preserving one-parameter action on a sphere has a global
Hamiltonian. A nontrivial action has at least two distinct fixed
points. Its orbits may be expressed in any initial stereographic atlas. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.ActionPoles
open Set Filter AxialSphere RotationAtlas SpherePotential AreaAction
open PoleTensors (Plane)
open scoped Topology ContDiff

structure Action where
  act : ℝ → Sphere → Sphere
  identity : ∀ p, act 0 p=p
  add : ∀ t s p, act (t+s) p=act t (act s p)
  plus : Chart
  minus : Chart
  plusGerm : ∀ p : Plane, (fun t => north (plus.flow (t,p))) =ᶠ[𝓝 (0:ℝ)] (fun t => act t (north p))
  minusGerm : ∀ p : Plane, (fun t => south (minus.flow (t,p))) =ᶠ[𝓝 (0:ℝ)] (fun t => act t (south p))
  plusDiff : ∀ t, Differentiable ℝ (fun p : Plane => (act t (north p)).val)
  minusDiff : ∀ t, Differentiable ℝ (fun p : Plane => (act t (south p)).val)
  orientedArea : ∀ p ∈ punctured, ∀ u v, plus.density (SphereAtlas.inversion p)*
    wedge (fderiv ℝ SphereAtlas.inversion p u) (fderiv ℝ SphereAtlas.inversion p v)=
    -(minus.density p*wedge u v)

namespace Action
variable (A : Action)
private theorem charts {p : Plane} (hp : p≠0) : north (SphereAtlas.inversion p)=south p := by
  have co : coords 1 (south p)=SphereAtlas.inversion p := by
    simpa only [south,neg_neg] using overlap (-1) (by norm_num) hp
  rw [← co]; apply right_inv
  change 0<1+1*((-1)*((1-q p)/(1+q p)))
  have pos := q_pos hp
  have eq : 1+1*((-1)*((1-q p)/(1+q p)))=2*q p/(1+q p) := by field_simp; ring
  rw [eq]; positivity

private theorem flow_d (C : Chart) (p : Plane) :
    HasDerivAt (fun t : ℝ => C.flow (t,p)) (C.velocity p) 0 :=
  ((C.reg p).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 (Chart.time_derivative p)

private theorem transform (p : Plane) (hp : p≠0) :
    fderiv ℝ SphereAtlas.inversion p (A.minus.velocity p)=A.plus.velocity (SphereAtlas.inversion p) := by
  have hd := (smooth_transition.differentiableOn (by decide)).differentiableAt (isOpen_ne.mem_nhds hp)
  have c := flow_d A.minus p
  have init : A.minus.flow (0,p)=p := A.minus.atZero _
  have left := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 c init.symm
  have right := flow_d A.plus (SphereAtlas.inversion p)
  have germ : (fun t : ℝ => SphereAtlas.inversion (A.minus.flow (t,p))) =ᶠ[𝓝 0]
      fun t => A.plus.flow (t,SphereAtlas.inversion p) := by
    filter_upwards [A.minusGerm p,A.plusGerm (SphereAtlas.inversion p),c.continuousAt.eventually_ne (init.trans_ne hp)]
      with t m n ne
    have same := (charts ne).trans (m.trans (by simpa only [charts hp] using n.symm))
    simpa only [north,left_inv] using congrArg (coords 1) same
  exact left.unique (right.congr_of_eventuallyEq germ)

def contraction : ClosedForm where
  plus := A.plus.form
  minus := -A.minus.form
  plusDiff := A.plus.form_diff
  minusDiff := A.minus.form_diff.neg
  plusClosed := A.plus.form_closed
  minusClosed p u v := by
    rw [fderiv_neg]; simp only [neg_apply,A.minus.form_closed p u v]
  transition p hp := by
    apply ContinuousLinearMap.ext; intro v
    change -(A.minus.density p*wedge (A.minus.velocity p) v) =
      A.plus.density (SphereAtlas.inversion p)*wedge (A.plus.velocity (SphereAtlas.inversion p))
        (fderiv ℝ SphereAtlas.inversion p v)
    rw [← A.transform p hp]
    exact (A.orientedArea p hp _ _).symm

theorem fixed (e : Plane → Sphere) (C : Chart) (p : Plane)
    (repr : ∀ x, (fun t : ℝ => e (C.flow (t,x))) =ᶠ[𝓝 0] fun t => A.act t (e x))
    (hd : ∀ t, Differentiable ℝ (fun x => (A.act t (e x)).val)) (z : C.velocity p=0) :
    ∀ t, A.act t (e p)=e p := by
  let f (t : ℝ) := (A.act t (e p)).val
  have df (t : ℝ) : HasDerivAt f 0 t := by
    have comp := ((hd t (C.flow (0,p))).hasFDerivAt.comp_hasDerivAt 0 (flow_d C p))
    rw [z,map_zero] at comp
    have eq : (fun u : ℝ => f (t+u)) =ᶠ[𝓝 0] (fun u => (A.act t (e (C.flow (u,p)))).val) := by
      filter_upwards [repr p] with u h
      simp only [f,A.add, h]
    have shifted : HasDerivAt (fun u => f (t+u)) 0 (t-t) := by rw [sub_self]; exact comp.congr_of_eventuallyEq eq
    simpa only [add_sub_cancel] using shifted.comp_sub_const t t
  intro t
  apply Subtype.ext
  have eq := is_const_of_deriv_eq_zero (fun u => (df u).differentiableAt) (fun u => (df u).deriv) t 0
  exact eq.trans (congrArg Subtype.val (A.identity _))

private theorem represent (p : Sphere) : (∃ q, north q=p) ∨ (∃ q, south q=p) := by
  rcases covers p with h|h
  · exact Or.inl ⟨_,right_inv 1 (by norm_num) p h⟩
  · exact Or.inr ⟨_,right_inv (-1) (by norm_num) p h⟩

/-- The global potential descends to the orbit space of this action. -/
theorem invariant_potential : ∃ H : Sphere → ℝ, Continuous H ∧
    (∀ p, HasFDerivAt (H ∘ north) (A.contraction.plus p) p) ∧
    (∀ p, HasFDerivAt (H ∘ south) (A.contraction.minus p) p) ∧
    ∀ t p, H (A.act t p)=H p := by
  obtain ⟨H,c,n,s⟩ := global_potential A.contraction
  refine ⟨H,c,n,s,?_⟩
  have annihilate (C : Chart) (p : Plane) : C.form p (C.velocity p)=0 := by
    simp only [Chart.form,smul_apply,smul_eq_mul,wedge_eval]; ring
  have leaf (e : Plane → Sphere) (C : Chart) (L : Plane → SpherePotential.Covector)
      (d : ∀ p, HasFDerivAt (H ∘ e) (L p) p)
      (g : ∀ p, (fun u : ℝ => e (C.flow (u,p))) =ᶠ[𝓝 0] fun u => A.act u (e p))
      (ann : ∀ p, L p (C.velocity p)=0) (p : Plane) :
      HasDerivAt (fun u => H (A.act u (e p))) 0 0 := by
    have der := (d p).comp_hasDerivAt_of_eq 0 (flow_d C p) (C.atZero p).symm
    rw [ann] at der
    exact der.congr_of_eventuallyEq ((g p).symm.mono (fun _ eq => congrArg H eq))
  have atZero (q : Sphere) : HasDerivAt (fun u => H (A.act u q)) 0 0 := by
    rcases represent q with ⟨p,rfl⟩|⟨p,rfl⟩
    · exact leaf north A.plus A.contraction.plus n A.plusGerm (annihilate _) p
    · apply leaf south A.minus A.contraction.minus s A.minusGerm _ p
      intro y; change -(A.minus.form y (A.minus.velocity y))=0
      rw [annihilate,neg_zero]
  intro t p
  let F (v : ℝ) := H (A.act v p)
  have all (v : ℝ) : HasDerivAt F 0 v := by
    have eq : (fun u : ℝ => H (A.act u (A.act v p)))=fun u => F (v+u) := by
      funext u; simp only [F,← A.add,add_comm u v]
    have z := atZero (A.act v p)
    rw [eq] at z
    have z' : HasDerivAt (fun u => F (v+u)) 0 (v-v) := by simpa only [sub_self] using z
    simpa only [add_sub_cancel] using z'.comp_sub_const v v
  have eq := is_const_of_deriv_eq_zero (fun u => (all u).differentiableAt) (fun u => (all u).deriv) t 0
  exact eq.trans (congrArg H (A.identity p))

theorem fixed_points (active : ∃ t p, A.act t p≠p) :
    ∃ a b : Sphere, a≠b ∧ (∀ t, A.act t a=a) ∧ (∀ t, A.act t b=b) := by
  have nz : (∃ p, A.contraction.plus p≠0) ∨ ∃ p, A.contraction.minus p≠0 := by
    by_contra! h
    obtain ⟨t,p,nontrivial⟩ := active
    rcases represent p with ⟨q,rfl⟩|⟨q,rfl⟩
    · exact nontrivial (A.fixed north A.plus q A.plusGerm A.plusDiff ((A.plus.form_zero_iff q).mp (h.1 q)) t)
    · have eq : -(A.minus.form q)=0 := h.2 q
      exact nontrivial (A.fixed south A.minus q A.minusGerm A.minusDiff ((A.minus.form_zero_iff q).mp (neg_eq_zero.mp eq)) t)
  obtain ⟨a,b,ne,h⟩ := two_zeros A.contraction nz
  have fix (p : Sphere) (hp : p=a ∨ p=b) : ∀ t, A.act t p=p := by
    rcases represent p with ⟨q,rfl⟩|⟨q,rfl⟩
    · exact A.fixed north A.plus q A.plusGerm A.plusDiff ((A.plus.form_zero_iff q).mp ((h q).1 hp))
    · have eq : -(A.minus.form q)=0 := (h q).2 hp
      exact A.fixed south A.minus q A.minusGerm A.minusDiff ((A.minus.form_zero_iff q).mp (neg_eq_zero.mp eq))
  exact ⟨a,b,ne,fix a (Or.inl rfl),fix b (Or.inr rfl)⟩

end Action
end KerrNewmanAdSMOTS.ActionPoles
