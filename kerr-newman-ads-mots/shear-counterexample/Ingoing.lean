import Overlap

noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Nagumo Treelabs.Cauchy Filter
open scoped Topology
set_option maxHeartbeats 2200000

/-- Time symmetry makes the ingoing form minus the outgoing shear, whose
overlap law is already known. -/
theorem ingoing_overlap (y : I → ℝ) (hu : t (embed y) ≠ 0) (i j : I) :
    let z := embed y
    pullTensor z (ingoing (invert z)) i j = ingoing z i j := by
  let z := embed y
  have hs : pullTensor z (shear true (invert z)) i j = shear false z i j :=
    outgoing_shear_overlap false y hu i j
  have lin (A : Tensor) : pullTensor z (fun k m => -A k m) i j = -pullTensor z A i j := by
    simp [pullTensor,tr2]; ring
  change pullTensor z (fun k m => -shear true (invert z) k m) i j = -shear true z i j
  rw [lin,hs,shear_chart false z]

theorem prescribed_forms_overlap (north : Bool) (y : I → ℝ) (hu : t (embed y) ≠ 0) (i j : I) :
    let z := embed y
    pullTensor z (areaSecond (!north) (invert z)) i j = areaSecond north z i j ∧
    pullTensor z (extrinsic (!north) (invert z)) i j = extrinsic north z i j := by
  let z := embed y
  have lin (A B : Tensor) (l r : ℂ) : pullTensor z (fun k m => l*A k m+r*B k m) i j =
      l*pullTensor z A i j+r*pullTensor z B i j := by simp [pullTensor,tr2]; ring
  have hs := outgoing_shear_overlap north y hu i j
  have hi := ingoing_overlap y hu i j
  dsimp only at hs hi ⊢
  let s := (Real.sqrt 2:ℂ)
  have add (p q : Tensor) : (fun k m => (p k m+q k m)/s) =
      (fun k m => s⁻¹*p k m+s⁻¹*q k m) := by funext k m; ring
  have sub (p q : Tensor) : (fun k m => (p k m-q k m)/s) =
      (fun k m => s⁻¹*p k m+(-s⁻¹)*q k m) := by funext k m; ring
  constructor
  · change pullTensor z (fun k m => (shear (!north) (invert z) k m-ingoing (invert z) k m)/s) i j = _
    rw [sub,lin,hs,hi]
    change s⁻¹*shear north z i j + -s⁻¹*ingoing z i j = (shear north z i j-ingoing z i j)/s
    ring
  · change pullTensor z (fun k m => (shear (!north) (invert z) k m+ingoing (invert z) k m)/s) i j = _
    rw [add,lin,hs,hi]
    change s⁻¹*shear north z i j + s⁻¹*ingoing z i j = (shear north z i j+ingoing z i j)/s
    ring

end Treelabs.SeedCharts
