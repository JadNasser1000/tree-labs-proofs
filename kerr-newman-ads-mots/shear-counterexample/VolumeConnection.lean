import VolumeDensity

noncomputable section
namespace Treelabs.VolumeDensity
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.SeedCharts Treelabs.GaussianRicci Filter
open scoped Matrix BigOperators Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
theorem volume_unit (n : Bool) (y : I → ℝ) :
    state n y .volume*state n y .invVolume=1 :=
  Subtype.ext (Germ.coe_eq.mpr (Treelabs.TimeGauge.reciprocal_volume n y))

private theorem twice (g v : Tensor2) (Γ : Index → Tensor2) (gi : g*v=1) (ig : v*g=1)
    (hm : ∀ a, md a g=(Γ a).transpose*g+g*Γ a) (e : Index) :
    (v*md e g).trace=2*(Γ e).trace := by
  rw [hm,Matrix.mul_add,Matrix.trace_add,← Matrix.mul_assoc v g,ig,Matrix.one_mul,
    Matrix.trace_mul_cycle' v (Γ e).transpose g,← Matrix.mul_assoc g v,gi,Matrix.one_mul,Matrix.trace_transpose]
  ring
private theorem block_trace (Q V : Spatial) (a : Index) :
    (block V*md a (block Q)).trace = (V*derivativeMatrix (coordinate a) Q).trace := by
  have tt (M : Spatial) : block M 0 0 = -1 := rfl
  have ts (M : Spatial) (i : Axis) : block M 0 i.succ = 0 := rfl
  have st (M : Spatial) (i : Axis) : block M i.succ 0 = 0 := rfl
  have ss (M : Spatial) (i j : Axis) : block M i.succ j.succ = M i j := rfl
  have negone : d (coordinate a) (-1)=0 := d_scalar _ (-1)
  have splitSum (f : Index → A) : (∑ k, f k)=f 0+∑ i : Axis, f i.succ := Fin.sum_univ_succ f
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,splitSum,tt,ts,st,ss,md,
    coordD,derivativeMatrix,Matrix.of_apply,d_zero,negone,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,zero_add]

/-- Differentiating the actual squared-volume identity identifies every
coordinate logarithmic volume derivative with the trace of the connection. -/
theorem density_derivative (n : Bool) (y : I → ℝ) (e : Index) :
    let w := state n y .volume
    let Γ := connection (block (G n y)) (block (V n y))
    coordD e w = w*(Γ e).trace := by
  let w := state n y .volume
  let r := state n y .invVolume
  let Q := G n y
  let V₀ := V n y
  let g := block Q
  let v := block V₀
  let Γ := connection g v
  obtain ⟨hs,_,gi,_,ig⟩ := metric_facts n y
  have t := twice g v Γ (block_inv _ _ gi) (block_inv _ _ ig) (metric_compatible _ _
    (block_sym _ hs) (block_inv _ _ gi)) e
  have hdet : w*w=Q.det := metric_density n y
  have he := congrArg (d (coordinate e)) hdet
  rw [d_mul,jacobi _ Q V₀ gi,← block_trace Q V₀ e,show (block V₀*md e (block Q)).trace =
    2*(Γ e).trace from t,← hdet] at he
  have hu : w*r=1 := volume_unit n y
  have h2 : half+half=1 := by change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
  have key : (half+half)*(w*r)*(d (coordinate e) w-w*(Γ e).trace)=0 := by
    linear_combination half*r*he
  rw [h2,hu,one_mul,one_mul] at key
  exact sub_eq_zero.mp key
end Treelabs.VolumeDensity
