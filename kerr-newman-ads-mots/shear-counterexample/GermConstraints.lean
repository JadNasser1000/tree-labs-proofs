import ConstraintUniqueness
import AnalyticGerms

noncomputable section
namespace Treelabs.GermConstraints
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.TimeChart Treelabs.EvolutionProgram
open Treelabs.ConstraintUniqueness Filter Metric
open scoped Topology BigOperators
theorem represented (a : A) : ∃ (f : Scalar) (h : AnalyticAt ℂ f 0), ofFun f h=a := by
  obtain ⟨a,ha⟩ := a
  induction a using Germ.inductionOn with | _ f => exact ⟨f,ha,rfl⟩
def repr (a : A) : Scalar := (represented a).choose
theorem regular (a : A) : AnalyticAt ℂ (repr a) 0 := (represented a).choose_spec.choose
theorem represents (a : A) : ofFun (repr a) (regular a)=a := (represented a).choose_spec.choose_spec
def InitialZero (a : A) := ∀ᶠ z : Point in 𝓝 0, repr a (0,z)=0

theorem initial_zero_germ : InitialZero 0 := by
  have e : (repr (0:A)) =ᶠ[𝓝 0] (fun _ => (0:ℂ)) :=
    (eq_iff _ _ (regular 0) analyticAt_const).mp (represents 0)
  have h : Tendsto (fun z : Point => ((0:ℂ),z)) (𝓝 0) (𝓝 (0:Event)) :=
    continuousAt_const.prodMk continuousAt_id
  exact h e

inductive Member {ι : Type} (C : ι → A) : A → Prop
  | gen (i : ι) : Member C (C i)
  | zero : Member C 0
  | add {f g} : Member C f → Member C g → Member C (f+g)
  | mul (a : A) {f} : Member C f → Member C (a*f)
  | deriv (i : Axis) {f} : Member C f → Member C (d (sp i) f)

theorem Member.neg {ι} {C : ι → A} {f} (h : Member C f) : Member C (-f) := by
  simpa using Member.mul (-1) h
theorem Member.sub {ι} {C : ι → A} {f g} (hf : Member C f) (hg : Member C g) : Member C (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem Member.sum {ι κ} {C : ι → A} (s : Finset κ) (f : κ → A) (h : ∀ j, Member C (f j)) :
    Member C (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Member.zero : Member C 0)
  | insert a s hs ih => rw [Finset.sum_insert hs]; exact (h a).add ih

private theorem small {E : Type} [SeminormedAddCommGroup E] {P : E → Prop}
    (h : ∀ᶠ x in 𝓝 0, P x) : ∀ᶠ R : ℝ in 𝓝 0, ∀ p ∈ ball (0:E) R, P p := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [gt_mem_nhds hr] with R hR p hp
  exact he (ball_subset_ball hR.le hp)
private theorem reread (a : A) (f : Scalar) (hf : AnalyticAt ℂ f 0) (h : ofFun f hf=a) :
    ∀ᶠ R : ℝ in 𝓝 0, Set.EqOn f (repr a) (disk R) :=
  small ((eq_iff f (repr a) hf (regular a)).mp (h.trans (represents a).symm))

private theorem transfer {ι : Type} {C : ι → A} {u} (h : Member C u) :
    ∀ᶠ R : ℝ in 𝓝 0, Generated R (repr ∘ C) (repr u) := by
  induction h with
  | gen i => exact Eventually.of_forall fun _ => Generated.gen i
  | zero =>
    filter_upwards [reread 0 0 analyticAt_const rfl] with R he
    exact Generated.equal Generated.zero he
  | @add f g _ _ hf hg =>
    have read : ofFun (repr f+repr g) ((regular f).add (regular g))=f+g := by
      change ofFun (repr f) (regular f)+ofFun (repr g) (regular g)=_; rw [represents,represents]
    filter_upwards [hf,hg,reread _ _ _ read] with R hF hG he
    exact (hF.add hG).equal he
  | @mul a f _ hf =>
    have read : ofFun (repr a*repr f) ((regular a).mul (regular f))=a*f := by
      change ofFun (repr a) (regular a)*ofFun (repr f) (regular f)=_; rw [represents,represents]
    filter_upwards [hf,small (regular a).eventually_analyticAt,reread _ _ _ read] with R hF hA he
    exact (Generated.mul _ hA hF).equal he
  | @deriv i f _ hf =>
    have read : ofFun (space i (repr f)) (analytic_diff (sp i) (regular f))=d (sp i) f := by
      exact congrArg (d (sp i)) (represents f)
    filter_upwards [hf,reread _ _ _ read] with R hF he
    exact (hF.deriv i).equal he

/-- Local analytic propagation with constraints expressed intrinsically as
germs. Finiteness selects one common ball for all generators and equations. -/
theorem propagate_germs {ι : Type} [Finite ι] (C : ι → A)
    (hz : ∀ i, InitialZero (C i)) (ht : ∀ i, Member C (d dt (C i))) : ∀ i, C i=0 := by
  have hol (i) := small (regular (C i)).eventually_analyticAt
  have init (i) := small (hz i)
  have evol (i) : ∀ᶠ R : ℝ in 𝓝 0, Generated R (repr ∘ C) (time (repr (C i))) := by
    have read : ofFun (time (repr (C i))) (analytic_diff dt (regular (C i)))=d dt (C i) := by
      exact congrArg (d dt) (represents (C i))
    filter_upwards [transfer (ht i),reread _ _ _ read] with R hR he
    exact hR.equal he.symm
  have common := ((eventually_all.mpr hol).and (eventually_all.mpr init)).and (eventually_all.mpr evol)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp common
  let R := δ/2
  have hR : 0<R := half_pos hδ
  have mem : R ∈ ball (0:ℝ) δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hR]; exact half_lt_self hδ
  obtain ⟨⟨ha,hi⟩,he⟩ := hball mem
  have allzero := propagate R hR (repr ∘ C) ha (fun i z hz => hi i z (by simpa using hz)) he
  intro i
  rw [← represents (C i)]
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR : (0:Event) ∈ disk R)] with p hp
  exact allzero i p hp
end Treelabs.GermConstraints
