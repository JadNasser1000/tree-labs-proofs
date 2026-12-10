import ActualShear
import Recenter
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Cauchy Treelabs.Nagumo Filter
open scoped Topology
set_option maxHeartbeats 2500000
def invert (z : Point) : Point := fun i => z i/t z
def jac (z : Point) (a i : I) := ident a i/t z - 2*z a*z i/(t z)^2
def pullCov (z : Point) (v : I → ℂ) (i : I) := tr2 fun a => jac z a i*v a
def pullTensor (z : Point) (m : Tensor) (i j : I) :=
  tr2 fun a => tr2 fun b => jac z a i * jac z b j * m a b

theorem inverse_radius (z : Point) (hu : t z ≠ 0) : t (invert z) = 1/t z := by
  simp only [t,invert]
  change (z 0/t z)^2+(z 1/t z)^2 = 1/t z
  field_simp; simp [t]

theorem inversion_involutive (z : Point) (hu : t z ≠ 0) : invert (invert z) = z := by
  funext i
  simp [invert,inverse_radius z hu,hu]

theorem inversion_latitude (north : Bool) (z : Point) (hu : t z ≠ 0) (hb : b z ≠ 0) :
    latitude (!north) (invert z) = latitude north z := by
  have hb' : 1+1/t z ≠ 0 := by
    intro e; apply hb; unfold b; field_simp at e; linear_combination e
  cases north <;> simp only [latitude,b,inverse_radius z hu] <;> norm_num <;>
    field_simp [hu,hb,hb'] <;> ring


private theorem line_coord (z : Point) (a i : I) :
    HasDerivAt (fun s : ℂ => (z+s • axis i) a) (axis i a) 0 := by
  simpa using (((hasDerivAt_id (0:ℂ)).mul_const (axis i a)).const_add (z a))
private theorem line_radius (z : Point) (i : I) :
    HasDerivAt (fun s : ℂ => t (z+s • axis i)) (2*z i) 0 := by
  apply (((line_coord z 0 i).pow 2).add ((line_coord z 1 i).pow 2)).congr_deriv
  fin_cases i <;> simp [axis]

theorem jacobian_inversion (z : Point) (hu : t z ≠ 0) (a i : I) :
    HasDerivAt (fun s : ℂ => invert (z+s • axis i) a) (jac z a i) 0 := by
  have h := (line_coord z a i).div (line_radius z i) (by simpa using hu)
  apply h.congr_deriv
  simp only [zero_smul,add_zero,jac]
  fin_cases a <;> fin_cases i <;> simp [axis,ident] <;>
    field_simp [hu]

theorem latitude_direction (north : Bool) (z : Point) (hb : b z ≠ 0) (i : I) :
    D i (latitude north) z = (if north then (-4:ℂ) else 4)*z i / (b z)^2 := by
  have ax (a : I) := (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt z
  have ht : AnalyticAt ℂ t z := ((ax 0).pow 2).add ((ax 1).pow 2)
  have hl : AnalyticAt ℂ (latitude north) z := by unfold latitude b; fun_prop (disch := exact hb)
  have lin : HasDerivAt (fun s : ℂ => z+s • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const (axis i)).const_add z
  have hc : HasFDerivAt (latitude north) (fderiv ℂ (latitude north) z) (z+(0:ℂ) • axis i) := by
    simpa using hl.differentiableAt.hasFDerivAt
  have h := (hc.comp_hasDerivAt 0 lin).deriv
  let c (v : ℂ) := hasDerivAt_const (0:ℂ) v
  have ht' := line_radius z i
  have hd : 1+t (z+(0:ℂ) • axis i) ≠ 0 := by simpa [b] using hb
  have hnum := (c (if north then (1:ℂ) else -1)).mul ((c 1).sub ht')
  have hquot := (hnum.div ((c 1).add ht') hd).deriv
  change fderiv ℂ (latitude north) z (axis i) = _
  rw [← h]
  change deriv (fun s : ℂ => latitude north (z+s • axis i)) 0 = _
  calc
    _ = _ := hquot
    _ = _ := by cases north <;> simp [b] <;> ring


private theorem b_invert (z : Point) (hu : t z ≠ 0) : b (invert z) = b z/t z := by
  simp only [b,inverse_radius z hu]; field_simp; ring

private theorem radial_cov (z : Point) (hu : t z ≠ 0) (i : I) :
    pullCov z (invert z) i = -z i/(t z)^2 := by
  fin_cases i <;> simp [pullCov,tr2,jac,ident,invert] <;> field_simp [hu] <;> unfold t <;> ring

private theorem pull_scale (z : Point) (c : ℂ) (v : I → ℂ) (i : I) :
    pullCov z (fun a => c*v a) i = c*pullCov z v i := by simp [pullCov,tr2]; ring

theorem latitude_covector_overlap (north : Bool) (z : Point) (hu : t z ≠ 0) (hb : b z ≠ 0)
    (i : I) : pullCov z (fun a => D a (latitude (!north)) (invert z)) i = D i (latitude north) z := by
  have hb' : b (invert z) ≠ 0 := by rw [b_invert z hu]; exact div_ne_zero hb hu
  have e : (fun a => D a (latitude (!north)) (invert z)) =
      fun a => ((if !north then (-4:ℂ) else 4)/(b (invert z))^2)*invert z a := by
    funext a; rw [latitude_direction _ _ hb']; ring
  rw [e,pull_scale,radial_cov z hu,latitude_direction _ _ hb,b_invert z hu]
  cases north <;> norm_num <;> field_simp [hu,hb]

/-- Pullback of the round seed metric. The inversion is conformal with
factor `1/|z|⁴`, and `b (invert z) = b z/|z|²`. -/
theorem seed_metric_overlap (s : ℂ) (z : Point) (hu : t z ≠ 0) (hb : b z ≠ 0) (i j : I) :
    pullTensor z (metric (s,invert z)) i j = metric (s,z) i j := by
  have hb' : b (invert z) = b z/t z := b_invert z hu
  have hj : pullTensor z ident i j = ident i j/(t z)^2 := by
    fin_cases i <;> fin_cases j <;> simp [pullTensor,tr2,jac,ident] <;>
      field_simp [hu] <;> unfold t <;> ring
  have lin (A : ℂ) : pullTensor z (fun k l => A*ident k l) i j = A*pullTensor z ident i j := by
    simp [pullTensor,tr2]; ring
  change pullTensor z (fun a c => 4/(b (invert z))^2*ident a c) i j = 4/(b z)^2*ident i j
  rw [lin,hj,hb']
  field_simp [hu,hb]

theorem seed_surface_overlap (y : I → ℝ) (hu : t (embed y) ≠ 0) (i j : I) :
    pullTensor (embed y) (h (invert (embed y))) i j = h (embed y) i j :=
  seed_metric_overlap 0 (embed y) hu (center_data y) i j

theorem connection_overlap (north : Bool) (y : I → ℝ) (_hu : t (embed y) ≠ 0) (i : I) :
    let z := embed y
    pullCov z (normalConnection (!north) (invert z)) i = normalConnection north z i := by
  simp [pullCov,tr2,normalConnection]


def covNorm (m : Tensor) (v : I → ℂ) :=
  tr2 fun a => tr2 fun b => inverse m a b*v a*v b
private def adjNum (m : Tensor) (v : I → ℂ) :=
  m 1 1*v 0^2 - (m 0 1+m 1 0)*v 0*v 1 + m 0 0*v 1^2
private theorem norm_adj (m : Tensor) (v : I → ℂ) : covNorm m v = adjNum m v/det m := by
  simp [covNorm,adjNum,tr2,inverse,div_eq_mul_inv]; ring

private theorem det_pull (z : Point) (m : Tensor) :
    det (pullTensor z m) = det (jac z)^2*det m := by
  simp only [det,pullTensor,tr2]; ring
private theorem numerator_pull (z : Point) (m : Tensor) (v : I → ℂ) :
    adjNum (pullTensor z m) (pullCov z v) = det (jac z)^2*adjNum m v := by
  simp only [adjNum,det,pullTensor,pullCov,tr2]; ring

theorem jacobian_determinant (z : Point) (hu : t z ≠ 0) :
    det (jac z) = -1/(t z)^2 := by
  simp [det,jac,ident]; field_simp [hu]; unfold t; ring

theorem norm_pull (z : Point) (m : Tensor) (v : I → ℂ) (hu : t z ≠ 0) :
    covNorm (pullTensor z m) (pullCov z v) = covNorm m v := by
  rw [norm_adj,norm_adj,numerator_pull,det_pull]
  have he : det (jac z) ≠ 0 := by rw [jacobian_determinant z hu]; exact div_ne_zero (by norm_num) (pow_ne_zero _ hu)
  exact mul_div_mul_left _ _ (pow_ne_zero 2 he)

private theorem pull_tracefree (z : Point) (m : Tensor) (v : I → ℂ) (c : ℂ) (i j : I) :
    pullTensor z (fun a b => v a*v b-c*m a b/2) i j =
      pullCov z v i*pullCov z v j-c*pullTensor z m i j/2 := by
  dsimp only [pullTensor,pullCov,tr2]; ring

theorem outgoing_shear_overlap (north : Bool) (y : I → ℝ) (hu : t (embed y) ≠ 0) (i j : I) :
    let z := embed y
    pullTensor z (shear (!north) (invert z)) i j = shear north z i j := by
  let z := embed y
  let v := fun a => D a (latitude (!north)) (invert z)
  let m := h (invert z)
  have hm : pullTensor z m = h z := by funext a b; exact seed_surface_overlap y hu a b
  have hv : pullCov z v = fun a => D a (latitude north) z := by
    funext a; exact latitude_covector_overlap north z hu (center_data y) a
  change pullTensor z (fun a b => v a*v b-covNorm m v*m a b/2) i j = _
  rw [pull_tracefree,← norm_pull z m v hu,hm,hv]
  rfl

theorem signed_fields_overlap (north : Bool) (z : Point) (_hu : t z ≠ 0) (_hb : b z ≠ 0) :
    electric (!north) (invert z) = electric north z ∧
    magnetic (!north) (invert z) = magnetic north z := by
  simp [electric,magnetic]
end Treelabs.SeedCharts
