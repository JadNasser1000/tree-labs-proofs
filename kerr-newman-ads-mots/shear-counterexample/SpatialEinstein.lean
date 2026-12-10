import GaussianRicci

noncomputable section
namespace Treelabs.SpatialEinstein
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.SeedCharts Treelabs.GaussianRicci Treelabs.MaxwellEvolution
open scoped Matrix BigOperators
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

def temporal (u : Slot → A) (i : Axis) := -(u .invVolume * tri (fun a => u (.metric i a)*u (.electric a)))
def form (u : Slot → A) : Tensor2 := Matrix.of (Fin.cases (Fin.cases 0 (temporal u)) (fun i =>
  Fin.cases (-(temporal u i)) (fun j => u (.magnetic i j))))
def pair (v F : Tensor2) (i j : Index) := ∑ a, ∑ b, v a b * F i a * F j b
def normF (v F : Tensor2) := ∑ i, ∑ j, v i j*pair v F i j
def source (g v F : Tensor2) (i j : Index) := 2*pair v F i j-half*g i j*normF v F
private def trU (u : Slot → A) (M : Axis → Axis → A) := tri fun a => tri fun b => u (.inv a b)*M a b
private def P (u : Slot → A) (i j : Axis) := -(temporal u i * temporal u j) +
  tri (fun a => tri fun b => u (.inv a b)*u (.magnetic i a)*u (.magnetic j b))
private def S (u : Slot → A) (i j : Axis) := 2*P u i j -
  half*u (.metric i j)*(trU u (P u)-trU u (fun a b => temporal u a*temporal u b))
private def Umetric (u : Slot → A) : Spatial := Matrix.of fun i j => u (.metric i j)
private def Uinverse (u : Slot → A) : Spatial := Matrix.of fun i j => u (.inv i j)

theorem maxwell_spatial (u : Slot → A) (i j : Axis) :
    source (block (Umetric u)) (block (Uinverse u)) (form u) i.succ j.succ = S u i j := by
  let w := block (Uinverse u)
  let F := form u
  have splitSum (f : Index → A) : (∑ k, f k) = f 0 + tri (fun a : Axis => f a.succ) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_three]; rfl
  have spat (i j : Axis) : pair w F i.succ j.succ = P u i j := by
    simp only [pair,splitSum,tri,w,F,block,Uinverse,P,form,Matrix.of_apply,Fin.cases_succ,Fin.cases_zero,
      zero_mul,mul_zero,add_zero,zero_add,neg_one_mul,neg_mul,mul_neg,neg_neg,neg_zero,one_mul]
  have zero : pair w F 0 0 = trU u (fun a b => temporal u a*temporal u b) := by
    simp only [pair,splitSum,tri,trU,w,F,block,Uinverse,form,Matrix.of_apply,Fin.cases_succ,Fin.cases_zero,
      zero_mul,mul_zero,add_zero,zero_add,mul_assoc]
  have h : normF w F = trU u (P u) - trU u (fun a b => temporal u a*temporal u b) := by
    have w₀ : w 0 0 = -1 := rfl
    have wl (a : Axis) : w a.succ 0 = 0 := rfl
    have wr (a : Axis) : w 0 a.succ = 0 := rfl
    have wij (a b : Axis) : w a.succ b.succ = u (.inv a b) := rfl
    simp only [normF,splitSum,tri,w₀,wl,wr,wij,spat,zero,
      zero_mul,zero_add,add_zero,neg_one_mul,trU]; ring
  change 2*pair w F i.succ j.succ-half*u (.metric i j)*normF w F = _
  rw [h,spat]; rfl

private def gammaU (u : Slot → A) (k i j : Axis) := half*tri fun l =>
  u (.inv k l)*(u (.spatial i l j)+u (.spatial j l i)-u (.spatial l i j))
private def ricU (u : Slot → A) (i j : Axis) := tri fun a =>
  (d (sp a) (gammaU u a i j)-d (sp j) (gammaU u a i a)) +
    tri (fun b => gammaU u a a b*gammaU u b i j-gammaU u a j b*gammaU u b i a)
private def quadU (u : Slot → A) (i j : Axis) := tri fun a => tri fun b =>
  u (.second i a)*u (.inv a b)*u (.second b j)
private def velocity (u : Slot → A) (i j : Axis) :=
  -(trU u (fun a b => u (.second a b))*u (.second i j)) + 2*quadU u i j +
    scalar (-3)*u (.metric i j)+S u i j - ricU u i j

private theorem read_velocity (u : Slot → A) (i j : Axis) (h : i ≤ j) :
    germEval u (Treelabs.EinsteinEvolution.rhs (-3) (.second i j)) = velocity u i j := by
  have calcEq (i j : Axis) : germEval u (Treelabs.EinsteinEvolution.rhs (-3) (.second i j)) =
        velocity u (min i j) (max i j) := by
    -- The syntax evaluates subtraction as addition of negation.
    simp only [velocity,ricU,quadU,gammaU,trU,P,S,temporal,tri,sub_eq_add_neg]
    have halfC : half = scalar ((1/2:ℝ):ℂ) := by simp [half]
    rw [halfC]
    rfl
  simpa only [min_eq_left h,max_eq_right h] using calcEq i j

private theorem gamma_eq (n : Bool) (y : I → ℝ) (k i j : Axis) :
    gammaU (state n y) k i j = spatialConn (G n y) (V n y) i k j := by
  let u := state n y
  have hd (a b c : Axis) : u (.spatial a b c) = d (sp a) (G n y b c) := (derivatives n y a b c).1.symm
  unfold gammaU spatialConn spatialLower
  simp only [Fin.sum_univ_three,Matrix.of_apply,tri]
  change half*(_+_+_) = _
  simp only [← hd,V,Matrix.of_apply,u]; ring

private theorem gamma_sym (n : Bool) (y : I → ℝ) (k i j : Axis) :
    spatialConn (G n y) (V n y) i k j = spatialConn (G n y) (V n y) j k i := by
  have hg := (metric_facts n y).1
  have h : G n y i j=G n y j i := (congrArg (fun M : Spatial => M i j) hg).symm
  simp only [spatialConn,spatialLower,Matrix.of_apply]; apply Finset.sum_congr rfl; intro a _; rw [h]; ring

private theorem ric_eq (n : Bool) (y : I → ℝ) (i j : Axis) :
    ricU (state n y) i j = spatialRic (spatialConn (G n y) (V n y)) i j := by
  simp only [ricU,spatialRic,Fin.sum_univ_three,tri,gamma_eq]
  let γ := spatialConn (G n y) (V n y)
  have hs (a b c) : γ a b c = γ c b a := gamma_sym n y b a c
  change _ = _
  simp only [gamma_sym n y _ i j,gamma_sym n y _ i 0,gamma_sym n y _ i 1,gamma_sym n y _ i 2]
  ring

private theorem algebra (u : Slot → A) (k v : Spatial)
    (hK : ∀ i j, u (.second i j)=k i j) (hV : ∀ i j, u (.inv i j)=v i j)
    (ks : k.transpose=k) (vs : v.transpose=v) (i j : Axis) :
    trU u (fun a b => u (.second a b)) = ∑ a, (v*k) a a ∧
      2*quadU u i j = ∑ a, (k j a*(v*k) a i+(v*k) a j*k a i) := by
  have sk (a b) : k b a = k a b := congrArg (fun M : Spatial => M a b) ks
  have sv (a b) : v b a = v a b := congrArg (fun M : Spatial => M a b) vs
  simp only [trU,quadU,tri,Fin.sum_univ_three,Matrix.mul_apply,hK,hV]
  constructor
  · rw [sk 0 1,sk 0 2,sk 1 2]
  · simp only [sk i 0,sk i 1,sk i 2,sk j 0,sk j 1,sk j 2,sv 0 1,sv 0 2,sv 1 2]; ring

theorem ric_symmetric (g v : Tensor2) (gs : g.transpose=g) (vs : v.transpose=v) (gi : g*v=1)
    (i j : Index) :
    ric v (loweredR g (connection g v)) i j = ric v (loweredR g (connection g v)) j i := by
  have hp := (lower_symmetries g v gs gi).2.2.2
  simp only [ric,contract,sectionR,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [hp,show v b a=v a b from congrArg (fun M : Tensor2 => M a b) vs]

private theorem source_symmetric (g v F : Tensor2) (gs : g.transpose=g) (vs : v.transpose=v)
    (i j : Index) : source g v F i j = source g v F j i := by
  have sym : pair v F i j = pair v F j i := by
    unfold pair; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [show v b a=v a b from congrArg (fun M : Tensor2 => M a b) vs]; ring
  unfold source; rw [sym,show g i j=g j i from (congrArg (fun M : Tensor2 => M i j) gs).symm]

/-- All six spatial trace-reversed Einstein equations for the constructed
metric and Maxwell form, as equalities on an open four-dimensional germ. -/
theorem seed_spatial_einstein (n : Bool) (y : I → ℝ) (i j : Axis) :
    let g := block (G n y)
    let v := block (V n y)
    let F := form (state n y)
    let Γ := connection g v
    ric v (loweredR g Γ) i.succ j.succ = scalar (-3)*g i.succ j.succ + source g v F i.succ j.succ := by
  let u := state n y
  let k := K n y
  let M := V n y
  let g := block (G n y)
  let v := block M
  let F := form u
  let R := ric v (loweredR g (connection g v))
  obtain ⟨hG,hK,hInv,hV,_⟩ := metric_facts n y
  have ordered (i j : Axis) (le : i≤j) : R i.succ j.succ =
      scalar (-3)*g i.succ j.succ + source g v F i.succ j.succ := by
    have eqn : d dt (k i j) = velocity u i j := (evolution n y (.second i j)).trans (read_velocity u i j le)
    have sk : k j i = k i j := congrArg (fun m : Spatial => m i j) hK
    have calcRic := seed_ricci_projection n y i j
    change R i.succ j.succ = spatialRic _ i j + d dt (k j i) + _ * k j i - _ at calcRic
    obtain ⟨htr,hq⟩ := algebra u k M (fun _ _ => rfl) (fun _ _ => rfl) hK hV i j
    rw [sk,eqn,← ric_eq n y i j,← htr,← hq] at calcRic
    have hS : source g v F i.succ j.succ = S u i j := maxwell_spatial u i j
    rw [hS,calcRic]
    change ricU u i j + velocity u i j + trU u (fun a b => u (.second a b))*u (.second i j) -
      2*quadU u i j = scalar (-3)*u (.metric i j)+S u i j
    unfold velocity; ring
  rcases le_total i j with hij|hji
  · exact ordered _ _ hij
  · have sym := ric_symmetric g v (block_sym _ hG) (block_sym _ hV) (block_inv _ _ hInv) i.succ j.succ
    exact sym.trans ((ordered j i hji).trans (by
      rw [source_symmetric g v F (block_sym _ hG) (block_sym _ hV) j.succ i.succ,
        show g j.succ i.succ=g i.succ j.succ from congrArg (fun M : Tensor2 => M i.succ j.succ) (block_sym _ hG)]))
end Treelabs.SpatialEinstein
