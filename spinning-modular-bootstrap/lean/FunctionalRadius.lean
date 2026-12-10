import MassBridge

namespace ModularTwelve
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Continuous-spin disk radius from a vacuum-positive real functional and its bounded
holomorphic mixed difference. The Fourier strip estimate is displayed in the premises.
The two-dimensional mass estimates, telescoping, Fubini, physical slit potential and the
radius-error exponent are all proved in this implication. -/
theorem functional_radius_from_strip {α ε r : ℝ} (ha : 100≤α) (hε : 0<ε)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hs : ∀ p,f p.swap=f p)
    (hi : Integrable (fun p => |f p| * exp ((4*π*α+ε)*(p.1+p.2))) quadrantVolume)
    (hv : 0<(vacuumEvaluation α f).re) (hE : ∀ p,¬inDisk r p → 0≤f p)
    (hdec : Tendsto f (cocompact _) (𝓝 0)) (F : ℂ × ℂ → ℂ)
    (hreal : ∀ p : ℝ × ℝ,F ((p.1:ℂ),(p.2:ℂ))=(mixedDifference α f p:ℂ))
    (hcont : Continuous (fun p : ℝ × ℝ => F ((p.1:ℂ),(p.2:ℂ))))
    (hg : ∀ δ ∈ Icc 0 (r/√2), AnalyticOnNhd ℂ (diagonalSlice F δ) unitStrip)
    (he : ∀ δ ∈ Icc 0 (r/√2), ∀ z ∈ unitStrip, diagonalSlice F δ (-z)=diagonalSlice F δ z)
    (hstrip : ∀ δ ∈ Icc 0 (r/√2), ∀ z ∈ unitStrip, ‖diagonalSlice F δ z‖ ≤
      150*(4*π*α)*(∫ p in {p | inDisk r p},|signedCardy α f p| ∂quadrantVolume)) :
    criticalSlit-r ≤ radiusCoefficient*(log (4*π*α)/(4*π*α))^(2/3:ℝ) := by
  let D := {p | inDisk r p}
  let J := ∫ p in D,|signedCardy α f p| ∂quadrantVolume
  have hα : 2≤α := by linarith
  have hr0 : 0≤r := by linarith [critical_slit_value.1]
  obtain ⟨jp,inside,outside⟩ := difference_mass_inputs ha hε hr0 hr1.le f hf hs hi hv hE hdec
  have M := quadrant_cardy_mass hα F hcont.measurable r
  have sw (x y : ℝ) : F ((y:ℂ),(x:ℂ))=F ((x:ℂ),(y:ℂ)) := by
    rw [hreal (y,x),hreal (x,y)]
    apply congrArg Complex.ofReal
    unfold mixedDifference coordinateShift
    change f (y,x)-f (shiftedRadius α 1 y,x)-f (y,shiftedRadius α 1 x)+
      f (shiftedRadius α 1 y,shiftedRadius α 1 x)=_
    have e (u v : ℝ) : f (v,u)=f (u,v) := hs (u,v)
    rw [e x y,e x (shiftedRadius α 1 y),e (shiftedRadius α 1 x) y,
      e (shiftedRadius α 1 x) (shiftedRadius α 1 y)]
    ring
  have mag (p : ℝ × ℝ) : ‖F ((p.1:ℂ),(p.2:ℂ))‖=|mixedDifference α f p| := by
    rw [hreal p,Complex.norm_real,Real.norm_eq_abs]
  have hlarge : exp 1 ≤ 4*π*α := by
    have H := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=1) (by norm_num))).2
    nlinarith only [H,ha,mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (show 0≤α by linarith)]
  refine radius_from_quadrant_masses F hα hr hr1 jp hlarge hcont sw hg he hstrip ?_ ?_
  · rw [M.1]
    simpa only [mag] using inside
  · rw [M.2]
    simp only [mag]
    exact outside.trans (ENNReal.ofReal_le_ofReal (by change 4*J≤8*J; change 0<J at jp; linarith))

end ModularTwelve
