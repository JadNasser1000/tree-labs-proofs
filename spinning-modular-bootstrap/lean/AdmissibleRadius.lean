import EigenMeasurable
import FourierDecay
import IntegralAnalytic
import FunctionalRadius

namespace ModularTwelve
open Real Set Filter MeasureTheory

/-- Pointwise admissibility in the manuscript's real momentum variables. The complex
vacuum is evaluated by the negative Fourier continuation with its physical normalization. -/
def Admissible (α : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  2≤α ∧ (∀ x y : ℝ,f (-x,y)=f (x,y) ∧ f (x,-y)=f (x,y)) ∧
  (∀ p,f p.swap=f p) ∧
  (∃ ε : ℝ,0<ε ∧ Integrable (fun p => |f p| * exp ((4*π*α+ε)*(p.1+p.2))) quadrantVolume) ∧
  (∀ p : ℝ × ℝ,fourierContinuation (4*π*α) f ((p.1:ℂ),(p.2:ℂ))=(f p:ℂ)) ∧
  0<(vacuumEvaluation α f).re

theorem admissible_radius {α r : ℝ} (ha : 100≤α) (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit)
    {f : ℝ × ℝ → ℝ} (had : Admissible α f) (hE : ∀ p,¬inDisk r p → 0≤f p) :
    criticalSlit-r ≤ radiusCoefficient*(log (4*π*α)/(4*π*α))^(2/3:ℝ) := by
  obtain ⟨hα,_,hs,⟨ε,he,hi⟩,eig,hv⟩ := had
  have hf := (eigen_continuous eig hv).measurable
  have iw := (vacuum_disk_imbalance hα he hf hs hi hv hE).1
  exact functional_radius_from_strip ha he hr hr1 f hf hs hi hv hE
    (cosine_eigen_decay (by positivity) he.le hf hi eig) (factoredExtension α f)
    (factored_real_identity (by linarith) he.le hf hi eig) (factored_real_continuous ha hf iw)
    (fun δ _ => factored_slice_analytic ha hf iw δ) (fun δ _ z _ => factored_slice_even _ hs δ z)
    (fun δ _ z hz => factored_polystrip_bound ha he hf hs hi hv hE _
      (by simpa using hz.le) (by simpa using hz.le))

end ModularTwelve
