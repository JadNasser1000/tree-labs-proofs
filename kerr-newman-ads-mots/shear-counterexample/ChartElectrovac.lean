import CollarTerms
noncomputable section
namespace Treelabs.ChartElectrovac
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedGeometry Treelabs.SeedCharts
open Treelabs.RadialGauss Treelabs.GaussianRicci Treelabs.GaussianConstraints Treelabs.InitialConstraints
open Treelabs.CollarFields Treelabs.CollarBackground Treelabs.CollarProgram Treelabs.SeedTime Treelabs.CollarTerms
open Treelabs.RadialMomentum Treelabs.SpatialEinstein
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
private theorem pairTr (a b : I → I → A) :
    System.pairTrace a b=(Matrix.of a*Matrix.of b).trace := by
  simp [System.pairTrace,System.sum2,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
private theorem norm (n : Bool) (y : I → ℝ) :
    System.wNorm (O n y) (bg n y)=(∑ i, w n y i*(W n y *ᵥ w n y) i) := by
  simp only [System.wNorm,System.sum2,CollarTerms.raised,Matrix.mulVec,dotProduct,Fin.sum_univ_two,w]
  simp only [O,operation]; ring
private theorem square (n : Bool) (y : I → ℝ) :
    (mix (data n y)*mix (data n y)).trace =
      2*System.wNorm (O n y) (bg n y)+(L n y*L n y).trace := by
  rw [full_mix,mixed_square,norm]
private theorem divT (n : Bool) (y : I → ℝ) (j : I) :
    System.divT (O n y) (bg n y) j=divMixed (Gm n y) (L n y) j := by
  have v (a b : I) : System.mixedT (O n y) (bg n y) a b=L n y a b :=
    congrArg (fun m : Leaf => m a b) (mixed_second n y)
  simp only [System.divT,System.sum2,physical_conn,v,divMixed,Fin.sum_univ_two]; rfl
private theorem divw (n : Bool) (y : I → ℝ) :
    System.divW (O n y) (bg n y)=ConformalLeaf.divVec (Gm n y) (W n y *ᵥ w n y) := by
  obtain ⟨gs,_,gi,ig⟩ := cut_facts n y
  have pw : ConformalLeaf.dotg (Q n y) (W n y *ᵥ w n y)=w n y := by
    rw [ConformalLeaf.dotg,Matrix.mulVec_mulVec,show Q n y*W n y=1 from gi,Matrix.one_mulVec]
  rw [← ConformalLeaf.contracted _ _ _ _ _ ig pw (ConformalLeaf.metricity _ _ gs gi)]
  simp only [System.divW,System.sum2,ConformalLeaf.lap,Fin.sum_univ_two,CollarTerms.raised,physical_conn]; rfl

theorem seed_hamiltonian (n : Bool) (y : I → ℝ) :
    let s := data n y
    (InitialConstraints.inverse s*intrinsic (InitialConstraints.metric s) (InitialConstraints.inverse s)).trace+
      (mix s).trace^2-(mix s*mix s).trace=2*scalar (-3)+2*(electricField n y^2+magneticField n y^2) := by
  let u := U n y
  have K := seed_radial_gauss n y
  change _=(W n y*leafRic (Gm n y)).trace-2*dr (u .h)-(u .h)^2-(M n y*M n y).trace at K
  rw [physical_curvature] at K
  have h := collar_equations n y .h
  change dr (u .h)=System.half (O n y)*(u .v*((bg n y).scalar-number 2*System.lapHat (O n y) (bg n y))-
    System.pairTrace _ _-u .h*u .h+u .tau*u .tau-number 2*System.wNorm (O n y) (bg n y)-
    System.pairTrace _ _-number (2*(-3))-number 2*(u .e*u .e+u .b*u .b)) at h
  have c : number 2=2 := by rw [number_eq]; rfl
  have a : number (2*(-3))=2*scalar (-3) := by
    rw [number_eq,two_mul (scalar (-3))]; change scalar (((2*(-3):ℝ):ℂ))=scalar ((-3:ℂ)+(-3)); norm_num
  rw [hal,pairTr,mixed_shape,pairTr,mixed_second,c,a] at h
  have two : 2*Curvature.half=1 := by rw [two_mul]; change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
  have eq := congrArg (fun k : A => 2*k) h
  change 2*dr (u .h)=2*(Curvature.half*_) at eq
  rw [← mul_assoc,two,one_mul] at eq
  have tau : (mix (data n y)).trace=u .tau := initial_trace_second n y
  dsimp only
  rw [K,tau,square,eq]
  change _=2*scalar (-3)+2*((u .e)^2+(u .b)^2)
  ring

theorem seed_momentum (n : Bool) (y : I → ℝ) :
    ∀ j, momentum (spatialConn (InitialConstraints.metric (data n y)) (InitialConstraints.inverse (data n y)))
      (mix (data n y)) j=0 := by
  obtain ⟨gs,vs,_,_⟩ := cut_facts n y
  have mt := (traces n y).1
  have lt := (traces n y).2
  intro j
  rw [(init_blocks n y).1,(init_blocks n y).2,full_mix]
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [RadialMomentum.normal]
    change ConformalLeaf.divVec (Gm n y) (W n y *ᵥ w n y)-dr (L n y).trace-(M n y*L n y).trace=0
    rw [lt,← divw,collar_equations]
    change _-(System.divW (O n y) (bg n y)-System.pairTrace _ _)-_=0
    rw [pairTr,mixed_shape,mixed_second]; ring
  · rw [tangent _ _ _ _ _ gs vs]
    change dr (w n y j)+divMixed (Gm n y) (L n y) j+(M n y).trace*w n y j-da j (L n y).trace=0
    rw [lt,mt,← divT,show w n y j=U n y (.w j) from rfl,collar_equations]
    change (da j (U n y .tau)-System.divT (O n y) (bg n y) j-U n y .h*U n y (.w j))+_+_-_=0
    ring

/-- All ten four-dimensional Einstein equations for the analytic metric
of the prescribed charged rotating collar in every centered chart. -/
theorem seed_full_einstein (n : Bool) (y : I → ℝ) (a b : Index) :
    let g := SeedGeometry.block (G n y)
    let v := SeedGeometry.block (V n y)
    ric v (loweredR g (connection g v)) a b=
      scalar (-3)*g a b+source g v (form (state n y)) a b :=
  ((seed_field_equations_iff_collar_geometry n y).mpr ⟨seed_hamiltonian n y,seed_momentum n y⟩) a b
end Treelabs.ChartElectrovac
