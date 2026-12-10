import GermPullback
noncomputable section
namespace Treelabs.ChartUniqueness
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.GermConstraints Treelabs.InitialRestriction
open Treelabs.SeedGeometry Treelabs.SeedTime Treelabs.SeedCharts Treelabs.GermPullback
open Treelabs.CollarFields
private theorem product {ι : Type} (C : ι → A) (a b x y : A)
    (ha : Member C (a-b)) (hx : Member C (x-y)) : Member C (a*x-b*y) := by
  have eq : a*x-b*y=x*(a-b)+b*(x-y) := by ring
  rw [eq]; exact (ha.mul x).add (hx.mul b)
private theorem plus {ι : Type} (C : ι → A) (a b x y : A)
    (ha : Member C (a-b)) (hx : Member C (x-y)) : Member C ((a+x)-(b+y)) := by
  have eq : (a+x)-(b+y)=(a-b)+(x-y) := by ring
  rw [eq]; exact ha.add hx
private theorem minus {ι : Type} (C : ι → A) (a b : A)
    (ha : Member C (a-b)) : Member C (-a- -b) := by
  have eq : -a- -b= -(a-b) := by ring
  rw [eq]; exact ha.neg
private theorem time_diff (u v : EvolutionProgram.Slot → A) (p : EvolutionProgram.Expr) :
    Member (fun i => u i-v i) (germEval u p-germEval v p) := by
  let C := fun i => u i-v i
  induction p with
  | known c => simpa only [germEval,sub_self] using (Member.zero : Member C 0)
  | var i => exact Member.gen i
  | neg _ ih => exact minus C _ _ ih
  | add _ _ ih jh => exact plus C _ _ _ _ ih jh
  | mul _ _ ih jh => exact product C _ _ _ _ ih jh
  | dx i _ ih => rw [germEval,germEval,← d_sub]; exact ih.deriv i

/-- Uniqueness against any analytic candidate for the actual Gaussian-time
initial value problem at the seed, including the auxiliary fields. -/
theorem time_unique (n : Bool) (y : I → ℝ) (v : EvolutionProgram.Slot → A)
    (hi : ∀ i, restrict (v i)=InitialConstraints.data n y i)
    (he : ∀ i, d dt (v i)=germEval v (EinsteinEvolution.rhs (-3) i)) :
    v=state n y := by
  let u := state n y
  let C := fun i => v i-u i
  have eq := propagate_germs C (fun i => (initial_iff _).mpr (by
    change restrict (v i-u i)=0; rw [map_sub,hi,show restrict (u i)=InitialConstraints.data n y i from seed_data n y i,sub_self])) (fun i => by
    change Member C (d dt (v i-u i)); rw [d_sub,he,show d dt (u i)=_ from evolution n y i]
    exact time_diff v u _)
  funext i; exact sub_eq_zero.mp (eq i)

private theorem collar_diff (u v : Collar.Slot → A) (p : CollarProgram.Expr) :
    Member (fun i => exchange.pull (u i-v i))
      (exchange.pull (evaluate u p-evaluate v p)) := by
  let C := fun i => exchange.pull (u i-v i)
  induction p with
  | known f => simpa only [evaluate,sub_self,map_zero] using (Member.zero : Member C 0)
  | var i => exact Member.gen i
  | neg p ih =>
    simp only [evaluate,map_sub,map_neg] at ih ⊢
    exact minus _ _ _ ih
  | add p q ih jh =>
    simp only [evaluate,map_sub,map_add] at ih jh ⊢
    exact plus _ _ _ _ _ ih jh
  | mul p q ih jh =>
    simp only [evaluate,map_sub,map_mul] at ih jh ⊢
    exact product _ _ _ _ _ ih jh
  | dx i p ih =>
    change Member C (exchange.pull (d (sp i.succ) _-d (sp i.succ) _))
    rw [← d_sub,← ex_ang i,← linear_chain]; exact ih.deriv i.succ

/-- Equality of genuine analytic collar solutions for the same prescribed
differential polynomial once their values on the whole radial zero slice agree. -/
theorem collar_unique (n : Bool) (y : I → ℝ) (v : Collar.Slot → A)
    (hi : ∀ i, restrict (exchange.pull (v i))=restrict (exchange.pull (U n y i)))
    (he : ∀ i, dr (v i)=evaluate v (CollarProgram.rhs (prescribed n y) i)) :
    v=U n y := by
  let u := U n y
  let C := fun i => exchange.pull (v i-u i)
  have eq := propagate_germs C (fun i => (initial_iff _).mpr (by
    change restrict (exchange.pull (v i-u i))=0; rw [map_sub,map_sub,hi]; exact sub_self _)) (fun i => by
    change Member C (d dt (exchange.pull (v i-u i)))
    rw [linear_chain,ex_time,d_sub,show d (sp 0) (v i)=_ from he i,
      show d (sp 0) (u i)=_ from evolved n y i]; exact collar_diff v u _)
  funext i
  have e := congrArg exchange.pull (eq i)
  change exchange.pull (exchange.pull (v i-u i))=exchange.pull 0 at e
  rw [involution,map_zero] at e
  exact sub_eq_zero.mp e
end Treelabs.ChartUniqueness
