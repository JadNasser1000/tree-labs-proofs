import EinsteinResidual
import GermConstraints

noncomputable section
namespace Treelabs.EinsteinResidual
open Treelabs.AnalyticGerms Treelabs.Curvature Treelabs.SeedGeometry Treelabs.SeedCharts
open Treelabs.SpatialEinstein Treelabs.MaxwellStress Treelabs.Directions Treelabs.EvolutionProgram
open Treelabs.GermConstraints Filter
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 2000000

def constraint (n : Bool) (y : I → ℝ) (b : Index) :=
  reversed (block (G n y)) (block (V n y)) (field n y) 0 b

private theorem normal_evolution (n : Bool) (y : I → ℝ) (b : Index) :
    Member (constraint n y) (d dt (constraint n y b)) := by
  let C := constraint n y
  let Q := G n y
  let W := V n y
  let g := block Q
  let v := block W
  let Γ := connection g v
  let Z := reversed g v (field n y)
  obtain ⟨sym,_,_,shape⟩ := seed_residual_shape n y
  have all (a c : Index) : Member C (Z a c) := by
    refine Fin.cases (Member.gen c) (fun a => ?_) a
    refine Fin.cases ?_ (fun c => ?_) c
    · rw [show Z a.succ 0=Z 0 a.succ from congrArg (fun M : Tensor2 => M 0 a.succ) sym]
      exact Member.gen a.succ
    · rw [show Z a.succ c.succ=C 0*Q a c from shape a c,mul_comm]
      exact (Member.gen 0).mul _
  let corr (a c : Index) := ∑ k, (Γ a k c*Z k b+Γ a k b*Z c k)
  have lower (a c : Index) : Member C (corr a c) :=
    Member.sum _ _ fun k => ((all k b).mul _).add ((all c k).mul _)
  have splitSum (f : Index → A) : (∑ a, f a)=f 0+∑ i : Axis, f i.succ := Fin.sum_univ_succ f
  have tt : v 0 0 = -1 := rfl
  have ti (i : Axis) : v 0 i.succ = 0 := rfl
  have it (i : Axis) : v i.succ 0 = 0 := rfl
  have ss (a c : Axis) : v a.succ c.succ=W a c := rfl
  have hz : divergence v Γ Z b=0 := seed_residual_divergence n y b
  have hrow (a c : Index) : cov2 Γ Z a c b = coordD a (Z c b)-corr a c := cov_entries _ _ _ _ _
  simp only [divergence,splitSum,tt,ti,it,ss,zero_mul,Finset.sum_const_zero,zero_add,add_zero,
    neg_one_mul,hrow] at hz
  have t : d dt (C b) = corr 0 0 +
      ∑ a : Axis, ∑ c : Axis, W a c*(d (sp a) (Z c.succ b)-corr a.succ c.succ) := by
    change -(d dt (C b)-corr 0 0) + _ = 0 at hz
    simp only [coordD,coordinate,Fin.cases_succ] at hz
    linear_combination -hz
  rw [t]
  exact (lower 0 0).add (Member.sum _ _ fun a => Member.sum _ _ fun c =>
    (((all c.succ b).deriv a).sub (lower a.succ c.succ)).mul _)

/-- The full Einstein equations on the genuine analytic seed germ are
equivalent to four initial constraints on the three-dimensional Cauchy slice. -/
theorem seed_einstein_iff_initial (n : Bool) (y : I → ℝ) :
    (∀ a b : Index, let g := block (G n y); let v := block (V n y)
      ric v (loweredR g (connection g v)) a b =
        scalar (-3)*g a b+ source g v (form (state n y)) a b) ↔
    ∀ b, InitialZero (constraint n y b) := by
  let Q := G n y
  let g := block Q
  let v := block (V n y)
  let F := form (state n y)
  let R := ric v (loweredR g (connection g v))
  let T := field n y
  let Z := reversed g v T
  have hv : v.transpose=v := block_sym _ (metric_facts n y).2.2.2.1
  have here (a b : Index) : T a b=R a b-source g v F a b-scalar (-3)*g a b := by
    change R a b - stress g v F a b - scalar (-3)*g a b = _; rw [stress_eq _ _ _ hv]
  constructor
  · intro h
    have t : T=0 := by
      apply Matrix.ext; intro a b
      rw [here,show R a b=scalar (-3)*g a b+source g v F a b from h a b]
      change _ = 0; ring
    have zero : Z=0 := by simp [Z,reversed,t,contract]
    intro b
    have hh : constraint n y b = 0 := congrArg (fun M : Tensor2 => M 0 b) zero
    rw [hh]; exact initial_zero_germ
  · intro hz
    have hC := propagate_germs (constraint n y) hz (normal_evolution n y)
    obtain ⟨_,h00,h0i,_⟩ := seed_residual_shape n y
    have zero00 : T 0 0=0 := by
      have e : half*T 0 0=0 := h00.symm.trans (hC 0)
      have hh : half+half=1 := by change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
      calc T 0 0=(half+half)*T 0 0 := by rw [hh,one_mul]
           _ = 0 := by rw [add_mul,e,add_zero]
    have time (a : Axis) : T 0 a.succ=0 := (h0i a).symm.trans (hC a.succ)
    have z (a b : Index) : T a b=0 := by
      refine Fin.cases (Fin.cases zero00 time b) (fun a => ?_) a
      refine Fin.cases ?_ (fun b => field_spatial n y a b) b
      exact (congrArg (fun M : Tensor2 => M 0 a.succ) (field_symmetric n y)).trans (time a)
    intro a b
    change R a b=scalar (-3)*g a b+source g v F a b
    have h := z a b; rw [here] at h; linear_combination h
end Treelabs.EinsteinResidual
