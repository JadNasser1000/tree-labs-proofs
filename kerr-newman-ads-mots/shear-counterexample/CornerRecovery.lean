import SeedReality

noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Cauchy Treelabs.CollarProgram Treelabs.Nagumo
set_option maxHeartbeats 2500000

theorem free_velocity_trace (north : Bool) (z : Point) : trace (freeVelocity north z) = 0 := by
  simp only [trace,freeVelocity,ident,ite_true]; ring

theorem inverse_left (a : Tensor) (ha : det a ≠ 0) (i j : I) :
    prod2 a (inverse a) i j = ident i j := by
  fin_cases i <;> fin_cases j <;> simp [prod2,tr2,inverse,ident] <;>
    field_simp <;> simp_all [det] <;> ring

theorem product_assoc (a b c : Tensor) : prod2 (prod2 a b) c = prod2 a (prod2 b c) := by
  funext i j
  simp [prod2,tr2]; ring

theorem free_metric_fiber (h0 D0 : Point → Tensor) (z : Point) (i j : I) (s : ℂ) :
    freeMetric h0 D0 (s,z) i j =
      (h0 z i j + s*(2*prod2 (h0 z) (D0 z) i j) +
        s^2*prod2 (h0 z) (prod2 (D0 z) (D0 z)) i j) / (1+s^2*det (D0 z)) := by
  fin_cases j <;> simp [freeMetric,prod2,tr2,ident] <;> ring

theorem free_metric_first_derivative (h0 D0 : Point → Tensor) (z : Point) (i j : I) :
    HasDerivAt (fun s : ℂ => freeMetric h0 D0 (s,z) i j) (2*prod2 (h0 z) (D0 z) i j) 0 := by
  simp_rw [free_metric_fiber]
  let c (w : ℂ) := hasDerivAt_const (0:ℂ) w
  have id' := hasDerivAt_id (0:ℂ)
  apply (((((c _).add (id'.mul_const _)).add ((id'.pow 2).mul_const _))).div
    ((c _).add ((id'.pow 2).mul_const _)) (by norm_num)).congr_deriv
  norm_num

theorem area_jet_recovery (north : Bool) (z : Point) (hdet : det (h z) ≠ 0) (i j : I) :
    let A := areaSecond north z
    let H := trace (prod2 (inverse (h z)) A)
    (H*h z i j + 2*prod2 (h z) (freeVelocity north z) i j)/2 = A i j := by
  let a := h z
  let A := areaSecond north z
  let m := prod2 (inverse a) A
  have hleft : prod2 a (inverse a) = ident := by funext k l; exact inverse_left a hdet k l
  have hm : prod2 a m i j = A i j := by
    change prod2 a (prod2 (inverse a) A) i j = _
    rw [← product_assoc,hleft]
    fin_cases i <;> simp [prod2,tr2,ident]
  change (trace m*a i j + 2*prod2 a (fun k l => m k l - trace m/2*ident k l) i j)/2 = A i j
  rw [← hm]
  fin_cases j <;> simp [prod2,tr2,ident] <;> ring

/-- For any solution of the conformal gauge equation at the seed corner the
actual metric derivative yields its chosen second fundamental form. -/
theorem collar_metric_second_form (north : Bool) (z : Point) (hdet : det (h z) ≠ 0)
    (scale : ℂ → ℂ) (h0 : scale 0 = 1)
    (h1 : HasDerivAt scale (trace (prod2 (inverse (h z)) (areaSecond north z))) 0)
    (i j : I) :
    HasDerivAt (fun s : ℂ => scale s * freeMetric h (freeVelocity north) (s,z) i j)
      (2*areaSecond north z i j) 0 := by
  apply (h1.mul (free_metric_first_derivative h (freeVelocity north) z i j)).congr_deriv
  rw [h0,freeMetric_zero,one_mul]
  linear_combination 2 * area_jet_recovery north z hdet i j

/-- Recovery of the prescribed metric and second form by the constructed
solution at an arbitrary real chart center. -/
theorem seed_metric_initial_jet (north : Bool) (y : I → ℝ) (i j : I) :
    let U := canonical (prescribed north y) (seedCorner north y)
    let G := fun s : ℂ => U s .z 0 * freeMetric h (freeVelocity north) (s,embed y) i j
    G 0 = h (embed y) i j ∧ HasDerivAt G (2*areaSecond north (embed y) i j) 0 := by
  let z := embed y
  let U := canonical (prescribed north y) (seedCorner north y)
  obtain ⟨r,hr,ε,hε,u,hu,hi,hd⟩ := seed_chart_collar north y
  subst u
  have hzero : ‖(0:Point)‖ < r := by simpa using hr
  have h0 : U 0 .z 0 = 1 := hi .z 0 hzero
  have hH : U 0 .h 0 = trace (prod2 (inverse (h z)) (areaSecond north z)) := by
    exact (hi .h 0 hzero).trans (by simp only [seedCorner,shift,add_zero,z])
  have ds : HasDerivAt (fun s => U s .z 0) (trace (prod2 (inverse (h z)) (areaSecond north z))) 0 := by
    apply (hd 0 (by simpa using hε) .z 0 hzero).congr_deriv
    change U 0 .h 0 * U 0 .z 0 = _
    rw [hH,h0,mul_one]
  have hn : det (h z) ≠ 0 := by
    rw [regular_seed_determinant]
    exact pow_ne_zero _ (div_ne_zero (by norm_num) (pow_ne_zero _ (center_data y)))
  refine ⟨?_,collar_metric_second_form north z hn _ h0 ds i j⟩
  change U 0 .z 0 * freeMetric h (freeVelocity north) (0,z) i j = _
  rw [h0,one_mul,freeMetric_zero]

theorem prescribed_null_forms (north : Bool) (z : Point) (i j : I) :
    (extrinsic north z i j + areaSecond north z i j)/(Real.sqrt 2:ℂ) = shear north z i j ∧
    (extrinsic north z i j - areaSecond north z i j)/(Real.sqrt 2:ℂ) = ingoing z i j := by
  have hs : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  have hn : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  unfold extrinsic areaSecond
  constructor
  · field_simp; linear_combination -(shear north z i j)*hs
  · field_simp; linear_combination -(ingoing z i j)*hs
end Treelabs.SeedCharts
