import InitialRestriction

noncomputable section
namespace Treelabs.InitialConstraints
open Treelabs.AnalyticGerms Treelabs.Curvature Treelabs.SeedGeometry Treelabs.SeedCharts
open Treelabs.SpatialEinstein Treelabs.MaxwellStress Treelabs.Directions Treelabs.EvolutionProgram
open Treelabs.GaussianRicci Treelabs.EinsteinResidual Treelabs.GermConstraints Treelabs.SeedTime
open Treelabs.GaussianConstraints Treelabs.InitialRestriction
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 2200000

def data (n : Bool) (y : I → ℝ) (i : Slot) := lift (initial n y i) (initial_analytic n y i)
def metric (u : Slot → A) : Spatial := Matrix.of fun i j => u (.metric i j)
def inverse (u : Slot → A) : Spatial := Matrix.of fun i j => u (.inv i j)
def second (u : Slot → A) : Spatial := Matrix.of fun i j => u (.second i j)
def mix (u : Slot → A) := inverse u*second u
def matter (u : Slot → A) := stress (SeedGeometry.block (metric u)) (SeedGeometry.block (inverse u)) (form u)
def hamiltonian (u : Slot → A) :=
  let Q := metric u
  let W := inverse u
  let M := mix u
  (W*intrinsic Q W).trace + M.trace^2-(M*M).trace-2*scalar (-3)-2*matter u 0 0
def momentumDefect (u : Slot → A) (j : Axis) :=
  momentum (spatialConn (metric u) (inverse u)) (mix u) j-matter u 0 j.succ

private def readM {m k : Type} (M : Matrix m k A) : Matrix m k A := M.map restrict
private theorem rm_product {m k l : Type} [Fintype k] (M : Matrix m k A) (N : Matrix k l A) :
    readM (M*N) = readM M * readM N := by
  apply Matrix.ext; intro i j; simp [readM,Matrix.mul_apply]
private theorem rm_trace {m : Type} [Fintype m] (M : Matrix m m A) :
    restrict M.trace=(readM M).trace := by simp [readM,Matrix.trace]
private theorem rm_trans {m k : Type} (M : Matrix m k A) : readM M.transpose=(readM M).transpose := rfl
private theorem values (n : Bool) (y : I → ℝ) (i : Slot) : restrict (state n y i)=data n y i := seed_data n y i
private theorem rscalar (x : ℂ) : restrict (scalar x)=scalar x := rfl
private theorem conn (Q W : Spatial) (i : Axis) :
    readM (spatialConn Q W i)=spatialConn (readM Q) (readM W) i := by
  apply Matrix.ext; intro a b
  simp only [readM,Matrix.map_apply,spatialConn,Matrix.of_apply,map_sum,map_mul,spatialLower,
    half,rscalar,map_sub,map_add,spatial_derivative]
private theorem curv (Q W : Spatial) :
    readM (intrinsic Q W)=intrinsic (readM Q) (readM W) := by
  have c (a i j : Axis) : restrict (spatialConn Q W a i j)=spatialConn (readM Q) (readM W) a i j :=
    congrArg (fun M : Spatial => M i j) (conn Q W a)
  apply Matrix.ext; intro i j
  simp only [readM,Matrix.map_apply,intrinsic,Matrix.of_apply,spatialRic,map_sum,map_add,map_sub,
    map_mul,spatial_derivative]; change _=spatialRic (spatialConn (readM Q) (readM W)) i j
  simp only [c,spatialRic]
private theorem block_map (Q : Spatial) : readM (SeedGeometry.block Q)=SeedGeometry.block (readM Q) := by
  apply Matrix.ext; intro a b; refine Fin.cases ?_ (fun a => ?_) a <;>
    refine Fin.cases ?_ (fun b => ?_) b <;> simp [readM,SeedGeometry.block]
private theorem form_map (n : Bool) (y : I → ℝ) :
    readM (form (state n y))=form (data n y) := by
  apply Matrix.ext; intro a b; refine Fin.cases ?_ (fun a => ?_) a <;>
    refine Fin.cases ?_ (fun b => ?_) b <;>
    simp [readM,form,temporal,MaxwellEvolution.tri,values]
private theorem rm_sub {m k} (M N : Matrix m k A) : readM (M-N)=readM M-readM N := by
  apply Matrix.ext; intro i j; exact map_sub restrict (M i j) (N i j) 
private theorem rm_scale {m k} (w : A) (M : Matrix m k A) : readM (w • M)=restrict w • readM M := by
  apply Matrix.ext; intro i j; exact map_mul restrict w (M i j) 
private theorem rm_stress (g v F : Tensor2) : readM (stress g v F)=stress (readM g) (readM v) (readM F) := by
  simp only [stress,gram,contract,rm_sub,rm_scale,rm_trace,rm_product,rm_trans,map_ofNat,map_mul,half,rscalar]
private theorem data_fields (n : Bool) (y : I → ℝ) :
    readM (G n y)=metric (data n y) ∧ readM (V n y)=inverse (data n y) ∧
      readM (K n y)=second (data n y) := by
  refine ⟨?_,?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;> exact values n y _
private theorem data_restrict (n : Bool) (y : I → ℝ) :
    2*restrict (constraint n y 0)=hamiltonian (data n y) ∧ ∀ j : Axis,
      restrict (constraint n y j.succ)=momentumDefect (data n y) j := by
  let Q := G n y
  let W := V n y
  let B := K n y
  let u := data n y
  obtain ⟨hq,hw,hb⟩ := data_fields n y
  have q : readM Q=metric u := hq
  have w : readM W=inverse u := hw
  have k : readM B=second u := hb
  have matterEq (a b : Index) : restrict (stress (SeedGeometry.block Q) (SeedGeometry.block W) (form (state n y)) a b)=matter u a b := by
    change readM (stress _ _ _) a b=_
    rw [rm_stress,block_map,block_map,form_map,q,w]; rfl
  obtain ⟨H,P⟩ := seed_constraint_projections n y
  constructor
  · have e := congrArg restrict H
    change restrict (2*constraint n y 0)=restrict ((W*intrinsic Q W).trace+(W*B).trace^2-
      ((W*B)*(W*B)).trace-2*scalar (-3)-2*stress (SeedGeometry.block Q) (SeedGeometry.block W) (form (state n y)) 0 0) at e
    simp only [map_mul,map_ofNat,map_sub,map_add,map_pow,rm_trace,rm_product,curv,rscalar,matterEq,q,w,k] at e
    exact e
  · intro j
    have e := congrArg restrict (P j)
    have gamma (a b c : Axis) : restrict (spatialConn Q W a b c)=spatialConn (metric u) (inverse u) a b c :=
      congrArg (fun S : Spatial => S b c) ((conn Q W a).trans (by rw [q,w]))
    have m (a b : Axis) : restrict ((W*B) a b)=mix u a b :=
      congrArg (fun S : Spatial => S a b) ((rm_product W B).trans (by rw [w,k]; rfl))
    change restrict (constraint n y j.succ)=restrict (momentum (spatialConn Q W) (W*B) j-
      stress (SeedGeometry.block Q) (SeedGeometry.block W) (form (state n y)) 0 j.succ) at e
    simp only [momentum,map_sub,map_sum,map_add,map_mul,spatial_derivative,gamma,m,matterEq] at e
    exact e

/-- This equivalence leaves only three-dimensional expressions in the
explicit initial collar fields. No proper-time derivative occurs on its
right-hand side. -/
theorem seed_einstein_iff_collar (n : Bool) (y : I → ℝ) :
    (∀ a b : Index, let g := SeedGeometry.block (G n y); let v := SeedGeometry.block (V n y)
      ric v (loweredR g (connection g v)) a b =
        scalar (-3)*g a b+source g v (form (state n y)) a b) ↔
    hamiltonian (data n y)=0 ∧ ∀ j : Axis, momentumDefect (data n y) j=0 := by
  rw [seed_einstein_iff_initial]
  obtain ⟨h,m⟩ := data_restrict n y
  constructor
  · intro z
    rw [← h,(initial_iff _).mp (z 0),mul_zero]
    exact ⟨rfl,fun j => (m j).symm.trans ((initial_iff _).mp (z j.succ))⟩
  · rintro ⟨h₀,m₀⟩ b
    apply (initial_iff _).mpr
    refine Fin.cases ?_ (fun j => (m j).trans (m₀ j)) b
    have e := h.trans h₀
    have hh : half*2=1 := by rw [mul_two]; change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
    have a := congrArg (fun k => half*k) e
    simpa only [← mul_assoc,hh,one_mul,mul_zero] using a
end Treelabs.InitialConstraints
