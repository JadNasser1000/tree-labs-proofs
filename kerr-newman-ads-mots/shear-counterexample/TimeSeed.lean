import TimeEquations
noncomputable section
namespace Treelabs.TimeSeed
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedCharts Treelabs.CollarFields
open Treelabs.InversionGerm Treelabs.GermPullback Treelabs.GermConstraints
open Treelabs.TransitionDerivative Treelabs.BackgroundOverlap Treelabs.RadialGauss
open Treelabs.EvolutionProgram Treelabs.SeedGeometry Treelabs.SpatialNaturality Treelabs.InitialRestriction
open Treelabs.GaussianRicci Treelabs.TimeForms Treelabs.TimeMatrix Treelabs.TimeCandidate Treelabs.TimeEquations
open Treelabs.SeedTime Filter
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

/-- The spatial Ricci tensor of each evolved chart metric is symmetric. -/
theorem ric_sym (n : Bool) (y : I → ℝ) (i j : Axis) :
    spatialRic (spatialConn (G n y) (V n y)) i j=spatialRic (spatialConn (G n y) (V n y)) j i := by
  obtain ⟨gs,ks,gv,vs,_⟩ := metric_facts n y
  have a := seed_ricci_projection n y i j
  have b := seed_ricci_projection n y j i
  have s := SpatialEinstein.ric_symmetric (block (G n y)) (block (V n y)) (block_sym _ gs) (block_sym _ vs)
    (block_inv _ _ gv) i.succ j.succ
  have kk (a b : Axis) : K n y a b=K n y b a := congrFun (congrFun ks b) a
  dsimp only at a b
  rw [a,b] at s
  have e1 : d dt (K n y j i)=d dt (K n y i j) := by rw [kk]
  have e3 : (∑ a, (K n y j a*(V n y*K n y) a i+(V n y*K n y) a j*K n y a i))=
      ∑ a, (K n y i a*(V n y*K n y) a j+(V n y*K n y) a i*K n y a j) :=
    Finset.sum_congr rfl fun a _ => by rw [kk j a,kk i a]; ring
  linear_combination s-e1-(∑ a, (V n y*K n y) a a)*kk j i+e3

/-- Every chart development satisfies the hypotheses of tensorial transport. -/
theorem solution (n : Bool) (y : I → ℝ) : Solution (state n y) where
  eq := evolution n y
  gs := (metric_facts n y).1
  ks := (metric_facts n y).2.1
  vs := (metric_facts n y).2.2.2.1
  gv := (metric_facts n y).2.2.1
  vg := (metric_facts n y).2.2.2.2
  jet a i j := (derivatives n y a i j).1.symm
  fs := by
    apply Matrix.ext; intro i j
    exact congrFun (congrFun (MaxwellField.seed_form_skew n y) i.succ) j.succ
  rs := ric_sym n y

section
variable (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0)
/-- Absolute Jacobian determinant of the orientation-reversing inversion. -/
def σ : A := -(J y hu).det
def σi : A := -(SeedTransition.back y hu n).det
theorem adjugate_back : (J y hu).det • SeedTransition.back y hu n=(J y hu).adjugate := by
  calc _=SeedTransition.back y hu n*((J y hu).det • 1) := by rw [Matrix.mul_smul,Matrix.mul_one]
       _=SeedTransition.back y hu n*(J y hu*(J y hu).adjugate) := by rw [Matrix.mul_adjugate]
       _=_ := by rw [← Matrix.mul_assoc,(SeedTransition.inverse_j y hu n).1,Matrix.one_mul]
theorem weighted_back (i j : I) :
    σ y hu*SeedTransition.back y hu n i j= -(J y hu).adjugate i j := by
  rw [← adjugate_back n y hu]
  change -(J y hu).det*SeedTransition.back y hu n i j= -((J y hu).det*SeedTransition.back y hu n i j)
  ring
theorem frame : Frame (SeedTransition.m y hu) (H y hu) (P n y hu) (σ y hu) (σi n y hu) where
  toChange := change n y hu
  tH := dt_H y hu
  tP := dt_P n y hu
  tφ := dt_pull y hu
  sc _ := rfl
  unit := by
    change -(J y hu).det* -(SeedTransition.back y hu n).det=1
    rw [neg_mul_neg,← Matrix.det_mul,(SeedTransition.inverse_j y hu n).2,Matrix.det_one]
  tσ := by
    have z (a b : I) : d dt (J y hu a b)=0 := congrFun (congrFun (dt_J y hu) a) b
    change d dt (-(J y hu).det)=0
    rw [Matrix.det_fin_two,d_neg,d_sub,d_mul,d_mul]
    simp only [z,zero_mul,mul_zero,add_zero,sub_zero,neg_zero]
  piola b := by
    have a00 : (J y hu).adjugate 0 0=J y hu 1 1 := by rw [Matrix.adjugate_fin_two]; rfl
    have a10 : (J y hu).adjugate 1 0= -J y hu 1 0 := by rw [Matrix.adjugate_fin_two]; rfl
    have a01 : (J y hu).adjugate 0 1= -J y hu 0 1 := by rw [Matrix.adjugate_fin_two]; rfl
    have a11 : (J y hu).adjugate 1 1=J y hu 0 0 := by rw [Matrix.adjugate_fin_two]; rfl
    have rad : d (sp 0) (σ y hu)=0 := by
      have z (a b : I) : d (sp 0) (J y hu a b)=0 := jac_radial y hu a b
      change d (sp 0) (-(J y hu).det)=0
      rw [Matrix.det_fin_two,d_neg,d_sub,d_mul,d_mul]
      simp only [z,zero_mul,mul_zero,add_zero,sub_zero,neg_zero]
    have k0 : (∑ i : I, d (sp i.succ) (σ y hu*SeedTransition.back y hu n i 0))=0 := by
      rw [Fin.sum_univ_two,weighted_back,weighted_back,a00,a10]
      simp only [d_neg,neg_neg]
      have h : da 0 (J y hu 1 1)=da 1 (J y hu 1 0) := jac_mixed y hu 1 0 1
      linear_combination -h
    have k1 : (∑ i : I, d (sp i.succ) (σ y hu*SeedTransition.back y hu n i 1))=0 := by
      rw [Fin.sum_univ_two,weighted_back,weighted_back,a01,a11]
      simp only [d_neg,neg_neg]
      have h : da 0 (J y hu 0 1)=da 1 (J y hu 0 0) := jac_mixed y hu 0 0 1
      linear_combination h
    refine Fin.cases ?_ (fun j => ?_) b
    · rw [split3]
      simp only [P,e00,es0,mul_one,mul_zero,d_zero,Finset.sum_const_zero,add_zero]; exact rad
    · rw [split3]
      simp only [P,e0s,ess,mul_zero,d_zero,zero_add]
      exact (Fin.forall_fin_two (p := fun j => (∑ i : I, d (sp i.succ) (σ y hu*SeedTransition.back y hu n i j))=0)).mpr
        ⟨k0,k1⟩ j
end
end Treelabs.TimeSeed
