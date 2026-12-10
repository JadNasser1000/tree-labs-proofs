import GaussianConstraints

noncomputable section
namespace Treelabs.InitialRestriction
open Treelabs.AnalyticGerms Treelabs.GermConstraints Treelabs.Directions Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.SeedTime Treelabs.SeedCharts Treelabs.TimeEvolution Filter
open scoped Topology Matrix

def plane : Event →L[ℂ] Event :=
  (ContinuousLinearMap.inr ℂ ℂ X).comp (ContinuousLinearMap.snd ℂ ℂ X)
private theorem zero_plane : plane 0=0 := map_zero _
private theorem tend : Tendsto plane (𝓝 0) (𝓝 0) := by simpa using plane.continuous.tendsto (0:Event)
private def raw (a : Raw) : Raw := Germ.map' (fun f => f ∘ plane) (fun _ _ h => h.comp_tendsto tend) a
private def restrict' (a : A) : A := ⟨raw a.1,by
  obtain ⟨a,ha⟩ := a
  induction a using Germ.inductionOn with | _ f =>
  have h : AnalyticAt ℂ f (plane 0) := by simpa only [zero_plane] using (show AnalyticAt ℂ f 0 from ha)
  exact h.comp (plane.analyticAt 0)⟩

def restrict : A →+* A where
  toFun := restrict'
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by obtain ⟨_,_,rfl⟩ := represented a; obtain ⟨_,_,rfl⟩ := represented b; rfl
  map_mul' a b := by obtain ⟨_,_,rfl⟩ := represented a; obtain ⟨_,_,rfl⟩ := represented b; rfl

theorem initial_iff (a : A) : InitialZero a ↔ restrict a=0 := by
  have h := represents a
  constructor
  · intro e
    rw [← h]; apply Subtype.ext; apply Germ.coe_eq.mpr
    exact (continuous_snd.continuousAt (x := (0:Event))).tendsto e
  · intro e
    rw [← h] at e
    have eq : (fun p : Event => GermConstraints.repr a (0,p.2)) =ᶠ[𝓝 0] (fun _ => 0) :=
      Germ.coe_eq.mp (congrArg Subtype.val e)
    have inn : Tendsto (fun z : X => ((0:ℂ),z)) (𝓝 0) (𝓝 (0:Event)) :=
      continuousAt_const.prodMk continuousAt_id
    exact inn eq

theorem spatial_derivative (i : Axis) (a : A) : restrict (d (sp i) a)=d (sp i) (restrict a) := by
  obtain ⟨f,hf,rfl⟩ := represented a
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [tend hf.eventually_analyticAt] with p hp
  have e := (hp.differentiableAt.hasFDerivAt.comp p plane.hasFDerivAt).fderiv
  change fderiv ℂ f (plane p) (sp i)=fderiv ℂ (f ∘ plane) p (sp i)
  rw [e]; rfl

def lift (f : X → ℂ) (hf : AnalyticAt ℂ f 0) : A :=
  ofFun (fun p : Event => f p.2) (by
    have h : AnalyticAt ℂ f ((ContinuousLinearMap.snd ℂ ℂ X) (0:Event)) := hf
    exact h.comp ((ContinuousLinearMap.snd ℂ ℂ X).analyticAt (0:Event)))
theorem seed_data (n : Bool) (y : I → ℝ) (i : Slot) :
    restrict (state n y i)=lift (initial n y i) (initial_analytic n y i) := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun p => (Treelabs.Directions.solution_equations (-3) _ (initial_analytic n y)).1 i p.2

theorem derivative_lift (i : Axis) (f : X → ℂ) (hf : AnalyticAt ℂ f 0) :
    d (sp i) (lift f hf)=lift (Treelabs.TimeChart.D i f)
      (((ContinuousLinearMap.apply ℂ ℂ (Treelabs.TimeChart.axis i)).analyticAt _).comp hf.fderiv) := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [(continuous_snd.continuousAt (x := (0:Event))).tendsto hf.eventually_analyticAt] with p hp
  have e := (hp.differentiableAt.hasFDerivAt.comp p (ContinuousLinearMap.snd ℂ ℂ X).hasFDerivAt).fderiv
  change fderiv ℂ (f ∘ Prod.snd) p (sp i)=_
  rw [e]; rfl
end Treelabs.InitialRestriction
