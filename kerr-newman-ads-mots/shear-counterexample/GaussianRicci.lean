import EinsteinDivergence

noncomputable section
namespace Treelabs.GaussianRicci
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.SeedCharts
open scoped Matrix BigOperators
set_option maxHeartbeats 2200000

/-- Ricci by direct contraction of the curvature of the coordinate connection. -/
theorem ric_connection (g v : Tensor2) (hv : v.transpose=v) (ig : v*g=1)
    (Γ : Index → Tensor2) (i j : Index) :
    ric v (loweredR g Γ) i j = ∑ a, riemann Γ a j a i := by
  change (∑ u, ∑ a, v u a*(g*riemann Γ a j) u i) = _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
  change (v.transpose*(g*riemann Γ a j)) a i = _
  rw [hv,← Matrix.mul_assoc,ig,Matrix.one_mul]

private theorem tt (Q : Spatial) : block Q 0 0 = -1 := rfl
private theorem ti (Q : Spatial) (a : Axis) : block Q 0 a.succ = 0 := rfl
private theorem it (Q : Spatial) (a : Axis) : block Q a.succ 0 = 0 := rfl
private theorem ij (Q : Spatial) (a b : Axis) : block Q a.succ b.succ = Q a b := rfl
private theorem c0 (a : Index) : coordD a 0 = 0 := d_zero _
private theorem cminus (a : Index) : coordD a (-1) = 0 := d_scalar _ (-1)
private theorem twice (w : A) : half * (2*w) = w := by
  have he : half+half=1 := by change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
  rw [two_mul,mul_add,← add_mul,he,one_mul]

def spatialLower (Q : Spatial) (a b c : Axis) :=
  half*(d (sp b) (Q a c)+d (sp c) (Q a b)-d (sp a) (Q b c))
def spatialConn (Q V : Spatial) (b : Axis) : Spatial :=
  Matrix.of fun a c => ∑ k, V a k*spatialLower Q k b c
def spatialRic (γ : Axis → Spatial) (i j : Axis) :=
  ∑ a, (d (sp a) (γ j a i) - d (sp j) (γ a a i) +
    (∑ k, γ a a k * γ j k i) - (∑ k, γ j a k * γ a k i))

structure Components (Γ : Index → Tensor2) (γ : Axis → Spatial) (K M : Spatial) : Prop where
  ttt : Γ 0 0 0 = 0
  tti : ∀ a : Axis, Γ 0 0 a.succ = 0
  itt : ∀ a : Axis, Γ a.succ 0 0 = 0
  tit : ∀ a : Axis, Γ 0 a.succ 0 = 0
  ijt : ∀ a b : Axis, Γ a.succ b.succ 0 = M b a
  tij : ∀ a b : Axis, Γ 0 a.succ b.succ = M a b
  itj : ∀ a b : Axis, Γ a.succ 0 b.succ = K a b
  ijk : ∀ a b c : Axis, Γ a.succ b.succ c.succ = γ a b c

theorem connection_components (Q V K : Spatial) (dh : ∀ i j, d dt (Q i j) = 2*K i j) :
    Components (connection (block Q) (block V)) (spatialConn Q V) K (V*K) := by
  let Γ := connection (block Q) (block V)
  have upper (a b : Index) : Γ a 0 b = -lower (block Q) 0 a b := by
    simp [Γ,connection,Fin.sum_univ_succ,tt,ti]
  have upperS (a b : Index) (k : Axis) : Γ a k.succ b =
      ∑ l : Axis, V k l*lower (block Q) l.succ a b := by
    simp [Γ,connection,Fin.sum_univ_succ,it,ij]
  have t₀ (a b : Axis) : lower (block Q) a.succ 0 b.succ = K a b := by
    simp only [lower,ij,it,ti,c0,add_zero,sub_zero,show coordD 0=d dt from rfl,dh,twice]
  have t₁ (a b : Axis) : lower (block Q) a.succ b.succ 0 = K a b := by
    simp only [lower,it,ij,c0,zero_add,sub_zero,show coordD 0=d dt from rfl,dh,twice]
  have t₂ (a b : Axis) : lower (block Q) 0 a.succ b.succ = -K a b := by
    simp only [lower,ti,ij,c0,zero_add,zero_sub,show coordD 0=d dt from rfl,dh,mul_neg,twice]
  have t₃ (a : Axis) : lower (block Q) a.succ 0 0 = 0 := by simp [lower,it,tt,cminus,c0]
  change Components Γ (spatialConn Q V) K (V*K)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [upper]; simp [lower,tt,cminus]
  · intro a; rw [upper]; simp [lower,tt,ti,c0,cminus]
  · intro a; rw [upper]; simp [lower,tt,ti,it,c0,cminus]
  · intro a; rw [upperS]; simp [t₃]
  · intro a b; rw [upperS]; simp only [t₁,Matrix.mul_apply]
  · intro a b; rw [upperS]; simp only [t₀,Matrix.mul_apply]
  · intro a b; rw [upper,t₂,neg_neg]
  · intro a b c; rw [upperS]; rfl

private theorem curv_terms (Γ : Index → Tensor2) (a b i j : Index) :
    riemann Γ a b i j = coordD a (Γ b i j) - coordD b (Γ a i j) +
      ((∑ k, Γ a i k*Γ b k j) - (∑ k, Γ b i k*Γ a k j)) := rfl

theorem gaussian_spatial_ricci (Γ : Index → Tensor2) (γ : Axis → Spatial) (K M : Spatial)
    (h : Components Γ γ K M) (i j : Axis) :
    (∑ a, riemann Γ a j.succ a i.succ) = spatialRic γ i j + d dt (K j i) +
      (∑ a, M a a)*K j i - ∑ a, (K j a*M a i+M a j*K a i) := by
  rw [Fin.sum_univ_succ]
  have first : riemann Γ 0 j.succ 0 i.succ =
      d dt (K j i) - ∑ a, K j a * M a i := by
    simp [curv_terms,Fin.sum_univ_succ,h.itj,h.tti,h.ttt,h.itt,h.tij,coordD,coordinate,d_zero]; abel
  have row (a : Axis) : riemann Γ a.succ j.succ a.succ i.succ =
      (d (sp a) (γ j a i) - d (sp j) (γ a a i) + (∑ k, γ a a k*γ j k i) - (∑ k, γ j a k*γ a k i)) +
        (M a a*K j i - M a j*K a i) := by
    simp only [curv_terms,Fin.sum_univ_succ,h.ijk,h.itj,h.ijt,coordD,coordinate,Fin.cases_succ]; ring
  rw [first]; simp only [row,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_mul,spatialRic]; ring

/-- Ricci components with a temporal argument, directly from the same
Christoffel symbols and their actual derivatives. -/
theorem gaussian_normal_ricci (Γ : Index → Tensor2) (γ : Axis → Spatial) (K M : Spatial)
    (h : Components Γ γ K M) (j : Axis) :
    (∑ a, riemann Γ a 0 a 0) = -(∑ a, d dt (M a a)) - ∑ a, ∑ k, M a k*M k a ∧
    (∑ a, riemann Γ a j.succ a 0) = ∑ a, (d (sp a) (M a j) - d (sp j) (M a a) +
      (∑ k, γ a a k*M k j) - (∑ k, γ j a k*M k a)) := by
  constructor
  · rw [Fin.sum_univ_succ]
    have row (a : Axis) : riemann Γ a.succ 0 a.succ 0 = -d dt (M a a) - ∑ k, M a k*M k a := by
      simp [curv_terms,Fin.sum_univ_succ,h.ttt,h.tit,h.ijt,h.tij,coordD,coordinate,d_zero]; abel
    rw [show riemann Γ 0 0 0 0=0 by simp [curv_terms]]; simp [row,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  · rw [Fin.sum_univ_succ]
    have first : riemann Γ 0 j.succ 0 0=0 := by simp [curv_terms,Fin.sum_univ_succ,h.ttt,h.tti,h.tit,h.itt,c0]
    rw [first,zero_add]; apply Finset.sum_congr rfl; intro a _
    simp only [curv_terms,Fin.sum_univ_succ,h.ijt,h.ijk,h.itt,coordD,coordinate,Fin.cases_succ,mul_zero,zero_add]
    ring

theorem seed_ricci_projection (n : Bool) (y : I → ℝ) (i j : Axis) :
    let Q := G n y
    let v := V n y
    let k := K n y
    let Γ := connection (block Q) (block v)
    let Ric := ric (block v) (loweredR (block Q) Γ)
    Ric i.succ j.succ = spatialRic (spatialConn Q v) i j + d dt (k j i) +
      (∑ a, (v*k) a a)*k j i - ∑ a, (k j a*(v*k) a i+(v*k) a j*k a i) := by
  obtain ⟨_,_,_,hv,hi⟩ := metric_facts n y
  apply (ric_connection _ _ (block_sym _ hv) (block_inv _ _ hi) _ _ _).trans
  exact gaussian_spatial_ricci _ _ _ _ (connection_components _ _ _
    (fun a b => (derivatives n y 0 a b).2)) i j
end Treelabs.GaussianRicci
