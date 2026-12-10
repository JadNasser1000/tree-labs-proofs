module
public import KerrNewmanAdSMOTS.AreaCoordinates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Passage from a meridian metric ds²+ρ(s)² dφ² to the area coordinate.
The continuous function ρ is an extension of its profile on the closed interval. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace KerrNewmanAdSMOTS.Meridian

def coord (ρ : ℝ → ℝ) (r2 s : ℝ) : ℝ := -1 + (∫ t in (0:ℝ)..s, ρ t)/r2

theorem coord_derivative (ρ : ℝ → ℝ) (hc : Continuous ρ) (r2 s : ℝ) :
    HasDerivAt (coord ρ r2) (ρ s / r2) s := by
  exact ((hc.integral_hasStrictDerivAt 0 s).hasDerivAt.div_const r2).const_add (-1)

theorem coord_bijective_on (ρ : ℝ → ℝ) (hc : Continuous ρ) {r2 L : ℝ}
    (hr : 0 < r2) (hL : 0 ≤ L) (hp : ∀ s ∈ Ioo (0:ℝ) L, 0 < ρ s)
    (area : ∫ t in (0:ℝ)..L, ρ t = 2*r2) :
    StrictMonoOn (coord ρ r2) (Icc 0 L) ∧ coord ρ r2 '' Icc 0 L = Icc (-1) 1 := by
  have c : Continuous (coord ρ r2) := continuous_iff_continuousAt.mpr
    fun s => (coord_derivative ρ hc r2 s).continuousAt
  have m : StrictMonoOn (coord ρ r2) (Icc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 L) c.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(coord_derivative ρ hc r2 x).deriv]
    exact div_pos (hp x hx) hr
  have h0 : coord ρ r2 0 = -1 := by simp [coord]
  have h1 : coord ρ r2 L = 1 := by rw [coord, area]; field_simp; ring
  refine ⟨m,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [← h0, ← h1]
    exact ⟨m.monotoneOn ⟨le_rfl,hL⟩ hx hx.1, m.monotoneOn hx ⟨hL,le_rfl⟩ hx.2⟩
  · simpa [h0,h1] using intermediate_value_Icc hL c.continuousOn

/-- Derivative of the canonical angular coefficient f=ρ²/r2 in the
interior. Here r2 denotes the constant squared area radius. -/
theorem first_profile {ρ f : ℝ → ℝ} {r2 s dρ df : ℝ} (hn : r2 ≠ 0) (hp : ρ s ≠ 0)
    (hc : Continuous ρ) (hρ : HasDerivAt ρ dρ s)
    (hf : HasDerivAt f df (coord ρ r2 s))
    (hg : (fun u => f (coord ρ r2 u)) =ᶠ[nhds s] (fun u => ρ u^2/r2)) : df = 2*dρ := by
  have hA := hf.comp s (coord_derivative ρ hc r2 s)
  have hB := ((hρ.pow 2).div_const r2).congr_of_eventuallyEq hg
  have eq := hA.unique hB
  field_simp at eq
  norm_num at eq
  apply mul_right_cancel₀ hp
  linarith only [eq]

theorem second_profile {ρ ρ' f' : ℝ → ℝ} {r2 s ddρ ddf : ℝ} (hn : r2 ≠ 0) (hp : ρ s ≠ 0)
    (hc : Continuous ρ) (hρ : HasDerivAt ρ' ddρ s)
    (hf : HasDerivAt f' ddf (coord ρ r2 s))
    (hg : (fun u => f' (coord ρ r2 u)) =ᶠ[nhds s] (fun u => 2*ρ' u)) :
    -(ddρ/ρ s) = -ddf/(2*r2) := by
  have hA := hf.comp s (coord_derivative ρ hc r2 s)
  have eq := hA.unique ((hρ.const_mul 2).congr_of_eventuallyEq hg)
  field_simp at eq ⊢
  nlinarith [eq]

end KerrNewmanAdSMOTS.Meridian
