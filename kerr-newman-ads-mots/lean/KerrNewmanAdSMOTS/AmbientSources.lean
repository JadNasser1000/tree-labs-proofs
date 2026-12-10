module
public import KerrNewmanAdSMOTS.EmbeddedBound

/-! Evaluate the full tensor Einstein--Maxwell equation on an embedded cut.
The ambient two-form and matter stress act on the native four-vectors. The
coordinate field equation is imposed in every normalized local spacetime chart,
independently of any surface, area coordinate, or choice of Maxwell components. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.AmbientSources
open Set Function Filter Real TubeNormal TubeDifferential TubeCurvature EmbeddedTube
open SphereHorizon TubeBound
open scoped Topology ContDiff
abbrev Index := Fin 4
abbrev Components := Index → Index → ℝ

def dualIndex : Index → Index := ![1,0,2,3]
def nullMetric (i j : Index) : ℝ := if dualIndex i=j then 1 else 0

/-- Eight pi times the electromagnetic stress in a null frame with positive
off-diagonal entry. The coordinate vector in direction one is minus the
future incoming null normal. -/
def electromagnetic (F : Components) (i j : Index) :=
  2*(∑ k, F i k*F j (dualIndex k)) -
  nullMetric i j*(∑ k, ∑ l, F k l*F (dualIndex k) (dualIndex l))/2

theorem electromagnetic_normal (F : Components) (skew : ∀ i j, F i j= -F j i) :
    -electromagnetic F 0 1=(F 0 1)^2+(F 2 3)^2 := by
  have diag (i : Index) : F i i=0 := by linarith [skew i i]
  simp [electromagnetic,nullMetric,dualIndex,Fin.sum_univ_succ,diag]
  rw [skew 1 0,skew 2 0,skew 3 0,skew 2 1,skew 3 1,skew 3 2]; ring

def pull (g : V → Form) (T : V → V) (i j : Nat) (p : V) :=
  g (T p) (vec T i p) (vec T j p)

/-- The symmetric metric components are read from their upper triangle. -/
def entry (g : V → Form) (T : V → V) (i j : Nat) := pull g T (min i j) (max i j)
def firstJet (g : V → Form) (T : V → V) : First :=
  fun k i j => coordD (entry g T i j) k 0
def secondJet (g : V → Form) (T : V → V) : Second :=
  fun k l i j => coordD (coordD (entry g T i j) l) k 0

def scalarCurvature (d : First) (e : Second) :=
  ricci d e 0 1+ricci d e 1 0+ricci d e 2 2+ricci d e 3 3
def einstein (d : First) (e : Second) (i j : Index) :=
  ricci d e i.val j.val-nullMetric i j * scalarCurvature d e/2

/-- The full field equation in arbitrary regular coordinates normalized at
their origin. The matter field is the physical stress tensor before multiplication by 8π. -/
structure Equations (g : V → Form) (Λ : ℝ) where
  maxwell : V → Form
  matter : V → Form
  skew : ∀ p u v, maxwell p u v= -maxwell p v u
  field : ∀ (T : V → V), ContDiffAt ℝ 3 T 0 → Bijective (fderiv ℝ T 0) →
    (∀ i j : Index, entry g T i j 0=nullMetric i j) → ∀ i j : Index,
    einstein (firstJet g T) (secondJet g T) i j+Λ*nullMetric i j=
      electromagnetic (fun k l => pull maxwell T k l 0) i j+8*π*pull matter T i j 0

/-- The tensor equation at just one physical point, in every normalized
coordinate system centered there. The two source tensors are their values at
that point. -/
structure EquationsAt (g : V → Form) (Λ : ℝ) (p : V) where
  maxwell : Form
  matter : Form
  skew : ∀ u v, maxwell u v= -maxwell v u
  field : ∀ (T : V → V), T 0=p → ContDiffAt ℝ 3 T 0 → Bijective (fderiv ℝ T 0) →
    (∀ i j : Index, entry g T i j 0=nullMetric i j) → ∀ i j : Index,
    einstein (firstJet g T) (secondJet g T) i j+Λ*nullMetric i j=
      electromagnetic (fun k l => maxwell (vec T k 0) (vec T l 0)) i j+
        8*π*matter (vec T i 0) (vec T j 0)

def Equations.atPoint {g : V → Form} {Λ : ℝ} (E : Equations g Λ) (p : V) : EquationsAt g Λ p where
  maxwell := E.maxwell p
  matter := E.matter p
  skew := E.skew p
  field T center reg inv normalized i j := by
    simpa only [pull,center] using E.field T reg inv normalized i j

private theorem normalized (S : Surface) (i j : Index) : entry S.ambient S.tube i j 0=nullMetric i j := by
  have h := (S.central_components (min i.val j.val) (max i.val j.val) (min_le_max)).self_of_nhds
  change S.component (min i.val j.val) (max i.val j.val) _=_ at h
  simp only [map_zero] at h
  change S.component (min i.val j.val) (max i.val j.val) 0=_
  rw [h]
  fin_cases i <;> fin_cases j <;> norm_num [TubeMetric.leaf,nullMetric,dualIndex,S.profileUnit,S.lapseUnit]

private theorem normals (S : Surface) : vec S.tube 0 0=S.k 0 ∧ vec S.tube 1 0= -(S.l 0) ∧
    vec S.tube 2 0=vec S.X 2 0 ∧ vec S.tube 3 0=vec S.X 3 0 := by
  simp [S.vector_at_center,Surface.frameVec,Surface.velocity,S.lapseUnit]

/-- The normal Einstein contraction follows from the full field equation.
All projections on the right are computed in the original ambient coordinates. -/
theorem normal_source_at (S : Surface) (Λ : ℝ) (E : EquationsAt S.ambient Λ (S.X 0)) :
    normalEinstein S.metric.d S.metric.e=Λ+
      (E.maxwell (S.k 0) (S.l 0))^2+
      (E.maxwell (vec S.X 2 0) (vec S.X 3 0))^2+8*π*E.matter (S.k 0) (S.l 0) := by
  let F (i j : Index) := E.maxwell (vec S.tube i 0) (vec S.tube j 0)
  have em := electromagnetic_normal F (fun i j => E.skew _ _)
  have h := E.field S.tube S.tube_center S.tube_reg S.chart_derivative_bijective (normalized S) 0 1
  change einstein S.metric.d S.metric.e 0 1+Λ*nullMetric 0 1=
    electromagnetic F 0 1+8*π*E.matter (vec S.tube 0 0) (vec S.tube 1 0) at h
  have eta : nullMetric 0 1=1 := by norm_num [nullMetric,dualIndex]
  simp only [einstein,eta,one_mul,mul_one] at h
  obtain ⟨k,l,u,v⟩ := normals S
  dsimp only [F] at em h
  norm_num only [Fin.val_zero,Fin.val_one,show ((2:Index):Nat)=2 from rfl,show ((3:Index):Nat)=3 from rfl,k,l,u,v,map_neg,neg_sq] at em h
  unfold normalEinstein
  unfold scalarCurvature at h
  linarith

theorem normal_source (S : Surface) (Λ : ℝ) (E : Equations S.ambient Λ) :
    normalEinstein S.metric.d S.metric.e=Λ+
      (E.maxwell (S.X 0) (S.k 0) (S.l 0))^2+
      (E.maxwell (S.X 0) (vec S.X 2 0) (vec S.X 3 0))^2+8*π*E.matter (S.X 0) (S.k 0) (S.l 0) :=
  normal_source_at S Λ (E.atPoint _)

/-- Matching the three physical observables reads the two-form and the matter
tensor on a single orthonormal null frame of the original embedding. -/
structure PhysicalCut (D : Data) (v : Scalar) (x : ℝ) (S : Surface)
    (E : Equations S.ambient D.Λ) : Prop extends EmbeddedBound.Geometry D v x S where
  electric : D.electric.rep (D.polar.heightOfArea x)=E.maxwell (S.X 0) (S.k 0) (S.l 0)
  magnetic : D.magnetic.rep (D.polar.heightOfArea x)=E.maxwell (S.X 0) (vec S.X 2 0) (vec S.X 3 0)
  matter : D.matter.rep (D.polar.heightOfArea x)=8*π*E.matter (S.X 0) (S.k 0) (S.l 0)

theorem cut_of_equations (D : Data) (v : Scalar) (x : ℝ) (S : Surface)
    (E : Equations S.ambient D.Λ) (c : PhysicalCut D v x S E) : EmbeddedBound.Cut D v x S := by
  refine ⟨c.toGeometry,0,0,0,0,?_⟩
  rw [HorizonFrame.maxwell_normal,c.electric,c.magnetic,c.matter,normal_source S D.Λ E]; ring

theorem negative_lambda_bound (D : Data) (hΛ : D.Λ<0) (v : Scalar) (pos : ∀ p, 0<v.fn p)
    (cuts : ∀ x ∈ Ioo (-1:ℝ) 1, ∃ (S : Surface) (E : Equations S.ambient D.Λ), PhysicalCut D v x S E) :
    let Q2 := (D.charge D.electric.rep)^2+(D.charge D.magnetic.rep)^2
    (8*π*D.spin)^2+(4*π*Q2)^2 ≤ D.area^2*(1-D.Λ*D.area/(4*π))*
      (1-D.Λ*D.area/(12*π))-(2/3:ℝ)*D.Λ*D.area^2*Q2 := by
  apply EmbeddedBound.negative_lambda_bound D hΛ v pos
  intro x hx
  obtain ⟨S,E,c⟩ := cuts x hx
  exact ⟨S,cut_of_equations D v x S E c⟩

end KerrNewmanAdSMOTS.AmbientSources
