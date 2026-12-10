import MixedDirections
import RealTime

noncomputable section
namespace Treelabs.MaxwellEvolution
open Treelabs.Directions Treelabs.TimeChart Treelabs.EvolutionProgram Treelabs.TimeEvolution
open Treelabs.SeedTime Treelabs.SeedCharts Metric Filter
open scoped Topology
set_option maxHeartbeats 2500000
abbrev Fields := Slot → Scalar

def tri {A : Type} [Add A] (g : Axis → A) := g 0 + g 1 + g 2
def lowerF (u : Fields) (i : Axis) : Scalar :=
  -(u .invVolume * tri fun a => u (.metric i a)*u (.electric a))
def upperF (u : Fields) (i j : Axis) : Scalar :=
  u .volume * tri fun a => tri fun b => u (.inv i a)*u (.inv j b)*u (.magnetic a b)
def B (u : Fields) (i j : Axis) := u (.magnetic i j)
def E (u : Fields) (i : Axis) := u (.electric i)
def magneticGauss (u : Fields) : Scalar := space 0 (B u 1 2) + space 1 (B u 2 0) + space 2 (B u 0 1)
def electricGauss (u : Fields) : Scalar := tri fun a => space a (E u a)

private theorem tri_analytic (f : Axis → Scalar) {p} (h : ∀ i, AnalyticAt ℂ (f i) p) :
    AnalyticAt ℂ (tri f) p := ((h 0).add (h 1)).add (h 2)
private theorem lower_analytic (u : Fields) {p} (h : ∀ i, AnalyticAt ℂ (u i) p) (i) :
    AnalyticAt ℂ (lowerF u i) p :=
  ((h _).mul (tri_analytic _ fun _ => (h _).mul (h _))).neg
private theorem upper_analytic (u : Fields) {p} (h : ∀ i, AnalyticAt ℂ (u i) p) (i j) :
    AnalyticAt ℂ (upperF u i j) p :=
  (h _).mul (tri_analytic _ fun _ => tri_analytic _ fun _ => ((h _).mul (h _)).mul (h _))

theorem flux_evolution (Λ : ℝ) (ini : Slot → Treelabs.TimeChart.Field) (hi : ∀ i, AnalyticAt ℂ (ini i) 0) :
    let U := solution Λ ini
    (∀ i j, time (B U i j) =ᶠ[𝓝 0] space i (lowerF U j) - space j (lowerF U i)) ∧
    ∀ i, time (E U i) =ᶠ[𝓝 0] -(tri fun a => space a (upperF U a i)) := by
  let U := solution Λ ini
  obtain ⟨_,eqn⟩ := solution_equations Λ ini hi
  constructor
  · intro i j; filter_upwards [eqn] with p hp
    have hf a b := space_line p a (lower_analytic U hp.1 b)
    change time (U (.magnetic i j)) p = space i (lowerF U j) p - space j (lowerF U i) p
    rw [hf,hf,hp.2]
    rfl
  · intro i; filter_upwards [eqn] with p hp
    have hf a b c := space_line p a (upper_analytic U hp.1 b c)
    change time (U (.electric i)) p = -(space 0 _ p + space 1 _ p + space 2 _ p)
    rw [hf,hf,hf,hp.2]
    rfl

private theorem dadd {v p : Event} {f g : Scalar} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    diff v (f+g) p = diff v f p + diff v g p :=
  congrArg (fun L : Event →L[ℂ] ℂ => L v) (hf.differentiableAt.hasFDerivAt.add hg.differentiableAt.hasFDerivAt).fderiv
private theorem dsub {v p : Event} {f g : Scalar} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    diff v (f-g) p = diff v f p - diff v g p :=
  congrArg (fun L : Event →L[ℂ] ℂ => L v) (hf.differentiableAt.hasFDerivAt.sub hg.differentiableAt.hasFDerivAt).fderiv
private theorem dneg {v p : Event} {f : Scalar} (hf : AnalyticAt ℂ f p) :
    diff v (-f) p = -diff v f p :=
  congrArg (fun L : Event →L[ℂ] ℂ => L v) hf.differentiableAt.hasFDerivAt.neg.fderiv
private theorem dtri (v : Event) (f : Axis → Scalar) (p : Event) (h : ∀ i, AnalyticAt ℂ (f i) p) :
    diff v (tri f) p = tri (fun i => diff v (f i) p) := by
  unfold tri; rw [dadd ((h 0).add (h 1)) (h 2),dadd (h 0) (h 1)]

/-- Faraday evolution preserves antisymmetry and the spatial equation dF=0.
This uses commutation of actual second derivatives, including time. -/
theorem magnetic_propagation (Λ : ℝ) (ini : Slot → Treelabs.TimeChart.Field)
    (hi : ∀ i, AnalyticAt ℂ (ini i) 0) :
    let U := solution Λ ini
    (∀ i j, B U i j + B U j i =ᶠ[𝓝 0] (fun p => ini (.magnetic i j) p.2 + ini (.magnetic j i) p.2)) ∧
    magneticGauss U =ᶠ[𝓝 0] (fun p => magneticGauss U (0,p.2)) := by
  let U := solution Λ ini
  have ha (i) := joint_time_analytic Λ ini hi i
  have he := (flux_evolution Λ ini hi).1
  obtain ⟨init,sol⟩ := solution_equations Λ ini hi
  constructor
  · intro i j
    apply (constant_time ((ha (.magnetic i j)).add (ha (.magnetic j i))) ?_).trans
    · exact Filter.Eventually.of_forall fun p => congrArg₂ (·+·) (init _ _) (init _ _)
    filter_upwards [sol,he i j,he j i] with p hp h₁ h₂
    change diff dt (_+_) p = 0
    rw [dadd (hp.1 _) (hp.1 _)]
    change time (B U i j) p + time (B U j i) p = 0
    rw [h₁,h₂]; simp only [Pi.sub_apply]; ring
  · have ag (p : Event) (h : ∀ i, AnalyticAt ℂ (U i) p) :=
      ((analytic_diff (sp 0) (h (.magnetic 1 2))).add (analytic_diff (sp 1) (h (.magnetic 2 0)))).add
        (analytic_diff (sp 2) (h (.magnetic 0 1)))
    apply constant_time (ag 0 ha)
    have hh (a i j : Axis) := congr_diff (sp a) (he i j)
    filter_upwards [sol,hh 0 1 2,hh 1 2 0,hh 2 0 1] with p hp h₀ h₁ h₂
    have hm (a b : Axis) := analytic_diff (sp a) (lower_analytic U hp.1 b)
    have hb (i j : Axis) := hp.1 (.magnetic i j)
    have hB (a i j) := analytic_diff (sp a) (hb i j)
    change diff dt ((_+_)+_) p = 0
    rw [dadd ((hB 0 1 2).add (hB 1 2 0)) (hB 2 0 1),dadd (hB 0 1 2) (hB 1 2 0)]
    change diff dt (diff (sp 0) (B U 1 2)) p + diff dt (diff (sp 1) (B U 2 0)) p +
      diff dt (diff (sp 2) (B U 0 1)) p = 0
    erw [mixed dt _ (hb 1 2),mixed dt _ (hb 2 0),mixed dt _ (hb 0 1)]
    erw [h₀,h₁,h₂,dsub (hm 1 2) (hm 2 1),dsub (hm 2 0) (hm 0 2),dsub (hm 0 1) (hm 1 0)]
    rw [mixed (sp 0) (sp 1) (lower_analytic U hp.1 2),
      mixed (sp 0) (sp 2) (lower_analytic U hp.1 1),mixed (sp 1) (sp 2) (lower_analytic U hp.1 0)]
    ring

private theorem upper_skew_point (u : Fields) (p : Event)
    (h : ∀ i j, B u i j p + B u j i p = 0) (i j) :
    upperF u i j p + upperF u j i p = 0 := by
  have diag (a : Axis) : u (.magnetic a a) p = 0 := by have := h a a; unfold B at this; linear_combination (1/2 : ℂ)*this
  have skew (a b : Axis) : u (.magnetic a b) p = -u (.magnetic b a) p :=
    eq_neg_of_add_eq_zero_left (h a b)
  simp only [upperF,tri,Pi.mul_apply,Pi.add_apply,diag,mul_zero,zero_add,add_zero]
  rw [skew 1 0,skew 2 0,skew 2 1]; ring

/-- The spatial Maxwell divergence of the electric flux density is constant
in time when the prescribed spatial Maxwell form is skew. -/
theorem electric_propagation (Λ : ℝ) (ini : Slot → Treelabs.TimeChart.Field)
    (hi : ∀ i, AnalyticAt ℂ (ini i) 0)
    (hsk : ∀ i j z, ini (.magnetic i j) z + ini (.magnetic j i) z = 0) :
    let U := solution Λ ini
    electricGauss U =ᶠ[𝓝 0] (fun p => electricGauss U (0,p.2)) := by
  let U := solution Λ ini
  have ha (i) := joint_time_analytic Λ ini hi i
  obtain ⟨_,sol⟩ := solution_equations Λ ini hi
  have hE := (flux_evolution Λ ini hi).2
  have hB := (magnetic_propagation Λ ini hi).1
  have hskew := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
    ((hB i j).trans (Filter.Eventually.of_forall fun p => hsk i j p.2))
  have hs (i j : Axis) : upperF U i j =ᶠ[𝓝 0] -upperF U j i := by
    filter_upwards [hskew] with p hp
    exact eq_neg_of_add_eq_zero_left (upper_skew_point U p hp i j)
  have hess (a b i j : Axis) := congr_diff (sp a) (congr_diff (sp b) (hs i j))
  have allH := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hess a b i j
  have de := Filter.eventually_all.mpr fun i => congr_diff (sp i) (hE i)
  have ag (p : Event) (h : ∀ i, AnalyticAt ℂ (U i) p) :=
    tri_analytic (fun i => space i (E U i)) (fun i => analytic_diff (sp i) (h (.electric i)))
  apply constant_time (ag 0 ha)
  have hn (b i j : Axis) : diff (sp b) (-upperF U i j) =ᶠ[𝓝 0] -diff (sp b) (upperF U i j) := by
    filter_upwards [sol] with p hp; exact dneg (upper_analytic U hp.1 i j)
  have negH := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => congr_diff (sp a) (hn b i j)
  filter_upwards [sol,allH,negH,de] with p hp hM hN hDE
  have hu (i j) := upper_analytic U hp.1 i j
  have hd (a i j) := analytic_diff (sp a) (hu i j)
  let H (a b i j : Axis) := diff (sp a) (diff (sp b) (upperF U i j)) p
  have skew (a b i j) : H a b i j = -H a b j i := (hM a b i j).trans
    ((hN a b j i).trans (dneg (hd b j i)))
  have sym (a b i j) : H a b i j = H b a i j := mixed _ _ (hu i j)
  have step (i : Axis) : diff dt (space i (E U i)) p = -tri (fun a => H i a a i) := by
    change diff dt (diff (sp i) (E U i)) p = _
    erw [mixed dt (sp i) (hp.1 (.electric i)),hDE i,dneg (tri_analytic _ (fun a => hd a a i)),
      dtri _ _ _ (fun a => hd a a i)]
  change diff dt (tri _) p = 0
  erw [dtri dt (fun a => space a (E U a)) p (fun a => analytic_diff (sp a) (hp.1 (.electric a)))]
  simp only [step,tri]
  have diag (a : Axis) : H a a a a = 0 := by linear_combination (1/2:ℂ)*(skew a a a a)
  simp only [diag,zero_add,add_zero]
  rw [skew 1 0 0 1,skew 2 0 0 2,skew 2 1 1 2,sym 1 0 1 0,sym 2 0 2 0,sym 2 1 2 1]
  ring
end Treelabs.MaxwellEvolution
