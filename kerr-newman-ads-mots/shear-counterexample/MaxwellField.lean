import VolumeDensity

noncomputable section
namespace Treelabs.MaxwellField
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.SeedCharts Treelabs.SpatialEinstein Treelabs.MaxwellEvolution
open Treelabs.SeedTime Treelabs.TimeEvolution Filter
open scoped Matrix BigOperators Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

def raisedDensity (w : A) (v F : Tensor2) := w • ((v*F)*v.transpose)
private def spatialDensity (u : Slot → A) (i j : Axis) :=
  u .volume * tri (fun a => tri fun b => u (.inv i a)*u (.inv j b)*u (.magnetic a b))

theorem seed_form_skew (n : Bool) (y : I → ℝ) :
    (form (state n y)).transpose = -form (state n y) := by
  let ini := initial n y
  let u := state n y
  have hs := (magnetic_propagation (-3) ini (initial_analytic n y)).1
  have z (i j : Axis) (x : X) : ini (.magnetic i j) x + ini (.magnetic j i) x=0 := by
    fin_cases i <;> fin_cases j <;> simp [ini,initial]
  have h (i j : Axis) : u (.magnetic j i) = -u (.magnetic i j) := by
    apply eq_neg_of_add_eq_zero_left; apply Subtype.ext; apply Germ.coe_eq.mpr
    filter_upwards [hs j i] with p hp; exact hp.trans (z j i _)
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · change (0:A) = -0; simp
    · rfl
  · refine Fin.cases ?_ (fun j => h i j) j
    change temporal u i = - -temporal u i; simp

def curl (F : Tensor2) (a b c : Index) := coordD a (F b c)+coordD b (F c a)+coordD c (F a b)
private theorem curl_permute (F : Tensor2) (hs : F.transpose= -F) (a b c : Index) :
    curl F a b c = curl F b c a ∧ curl F a b c = -curl F a c b := by
  have h (i j) : F j i = -F i j := congrArg (fun M : Tensor2 => M i j) hs
  constructor
  · unfold curl; abel
  · unfold curl; simp only [coordD]; rw [h c b,h a c,h b a]; simp [d_neg]; abel
private theorem repeated (F : Tensor2) (hs : F.transpose= -F) (a b : Index) : curl F a b b=0 := by
  have hh := (curl_permute F hs a b b).2
  have hz : (2:A)*curl F a b b = 0 := by linear_combination hh
  have half1 : half*2=1 := by rw [mul_two]; change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
  have e := congrArg (fun k => half*k) hz
  simpa only [← mul_assoc,half1,one_mul,mul_zero] using e

private theorem magnetic_eq (n : Bool) (y : I → ℝ) (a b : Axis) :
    let u := state n y
    d dt (u (.magnetic a b))=d (sp a) (temporal u b)-d (sp b) (temporal u a) := by
  exact (evolution n y (.magnetic a b)).trans (sub_eq_add_neg ..).symm

theorem seed_closed (n : Bool) (y : I → ℝ) (a b c : Index) :
    curl (form (state n y)) a b c=0 := by
  let u := state n y
  let F := form u
  have hs := seed_form_skew n y
  have rot := fun i j k => (curl_permute F hs i j k).1
  have swap := fun i j k => (curl_permute F hs i j k).2
  have spTriple : curl F (0:Axis).succ (1:Axis).succ (2:Axis).succ=0 := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    exact (Treelabs.SeedGauss.seed_gauss n y).mono fun p hp => hp.1
  have both (i j : Axis) : curl F 0 i.succ j.succ=0 := by
    change d dt (u (.magnetic i j))+d (sp i) (-(temporal u j))+d (sp j) (temporal u i)=0
    rw [magnetic_eq n y i j,d_neg]; abel
  have three (i j k : Axis) : curl F i.succ j.succ k.succ=0 := by
    by_cases e : j=k
    · subst k; exact repeated F hs _ _
    by_cases e' : i=j
    · subst j; exact (rot _ _ _).trans ((rot _ _ _).trans (repeated F hs _ _))
    by_cases e'' : i=k
    · subst k; exact (rot _ _ _).trans (repeated F hs _ _)
    have r2 := (rot (2:Axis).succ (0:Axis).succ (1:Axis).succ).trans spTriple
    have r1 := (rot (1:Axis).succ (2:Axis).succ (0:Axis).succ).trans r2
    have neg (i j k : Axis) (h : curl F i.succ j.succ k.succ=0) : curl F i.succ k.succ j.succ=0 := by
      rw [swap _ _ _,h,neg_zero]
    have enum : ∀ (x y z : Axis), y ≠ z → x ≠ y → x ≠ z →
        (x,y,z)=(0,1,2) ∨ (x,y,z)=(1,2,0) ∨ (x,y,z)=(2,0,1) ∨
        (x,y,z)=(0,2,1) ∨ (x,y,z)=(1,0,2) ∨ (x,y,z)=(2,1,0) := by decide
    rcases enum i j k e e' e'' with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl⟩ := h
    · exact spTriple
    · exact r1
    · exact r2
    · exact neg _ _ _ spTriple
    · exact neg _ _ _ r1
    · exact neg _ _ _ r2
  refine Fin.cases ?_ (fun a => ?_) a
  · refine Fin.cases ?_ (fun b => ?_) b
    · exact (rot _ _ _).trans ((rot _ _ _).trans (repeated F hs _ _))
    · exact Fin.cases ((rot _ _ _).trans (repeated F hs _ _)) (fun c => both b c) c
  · refine Fin.cases ?_ (fun b => ?_) b
    · exact Fin.cases (repeated F hs _ _) (fun c => (rot _ _ _).trans (both c a)) c
    · exact Fin.cases ((rot _ _ _).trans ((rot _ _ _).trans (both a b))) (fun c => three a b c) c

private theorem density_components (n : Bool) (y : I → ℝ) :
    let u := state n y
    let v := block (V n y)
    let D := raisedDensity (u .volume) v (form u)
    D 0 0=0 ∧ (∀ i : Axis, D 0 i.succ = u (.electric i)) ∧
      (∀ i : Axis, D i.succ 0 = -u (.electric i)) ∧
      ∀ i j : Axis, D i.succ j.succ = spatialDensity u i j := by
  let u := state n y
  let v := block (V n y)
  let F := form u
  let D := raisedDensity (u .volume) v F
  have skew : D.transpose = -D := by
    simp [D,raisedDensity,Matrix.transpose_mul,Matrix.transpose_smul,show F.transpose = -F from seed_form_skew n y,
      Matrix.mul_assoc]
  have rv : u .volume*u .invVolume=1 :=
    Subtype.ext (Germ.coe_eq.mpr (Treelabs.TimeGauge.reciprocal_volume n y))
  obtain ⟨_,_,_,_,iv⟩ := metric_facts n y
  have splitSum (f : Index → A) : (∑ k, f k) = f 0 + tri (fun a : Axis => f a.succ) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_three]; rfl
  have timeE (i : Axis) : D 0 i.succ = u (.electric i) := by
    have einv : (∑ a : Axis, (V n y) i a * (∑ b : Axis, G n y a b*u (.electric b))) = u (.electric i) := by
      let e : Axis → A := fun b => u (.electric b)
      change (V n y *ᵥ (G n y *ᵥ e)) i = e i
      rw [Matrix.mulVec_mulVec,iv,Matrix.one_mulVec]
    have h : D 0 i.succ = (u .volume*u .invVolume) *
        (∑ a : Axis, V n y i a * (∑ b : Axis, G n y a b*u (.electric b))) := by
      simp only [D,raisedDensity,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,splitSum,v,Treelabs.SeedGeometry.block,
        Matrix.of_apply,Fin.cases_zero,Fin.cases_succ,Matrix.transpose_apply,F,form,temporal,tri,
        V,G,Fin.sum_univ_three,u,zero_mul,mul_zero,zero_add,add_zero,neg_one_mul,neg_neg]; ring
    rw [h,rv,einv,one_mul]
  refine ⟨?_,timeE,fun i => ?_,fun i j => ?_⟩
  · change D 0 0=0
    have h : D 0 0 = -D 0 0 := congrArg (fun M : Tensor2 => M 0 0) skew
    have hh : (2:A)*D 0 0=0 := by linear_combination h
    have half1 : half*2=1 := by rw [mul_two]; change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
    have e := congrArg (fun k => half*k) hh
    simpa only [← mul_assoc,half1,one_mul,mul_zero] using e
  · exact (congrArg (fun M : Tensor2 => M 0 i.succ) skew).trans (congrArg Neg.neg (timeE i))
  · change D i.succ j.succ = _
    simp only [D,raisedDensity,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,splitSum,v,Treelabs.SeedGeometry.block,
      Matrix.of_apply,Fin.cases_zero,Fin.cases_succ,Matrix.transpose_apply,F,form,spatialDensity,tri,
      V,Fin.sum_univ_three,u,zero_mul,mul_zero,zero_add,add_zero]; ring

/-- The signed Maxwell two-form is closed, and the divergence of its
contravariant components times the actual volume density vanishes. -/
theorem seed_maxwell_equations (n : Bool) (y : I → ℝ) :
    let u := state n y
    let F := form u
    let v := block (V n y)
    let D := raisedDensity (u .volume) v F
    F.transpose= -F ∧ (∀ i j k, coordD i (F j k)+coordD j (F k i)+coordD k (F i j)=0) ∧
      u .volume*u .volume=(G n y).det ∧ ∀ j, (∑ a, coordD a (D a j))=0 := by
  let u := state n y
  let D := raisedDensity (u .volume) (block (V n y)) (form u)
  obtain ⟨t0,ti,it,ij⟩ := density_components n y
  refine ⟨seed_form_skew n y,seed_closed n y,Treelabs.VolumeDensity.metric_density n y,?_⟩
  intro j
  change (∑ a, coordD a (D a j))=0
  refine Fin.cases ?_ (fun j => ?_) j
  · have Gauss : tri (fun i : Axis => d (sp i) (u (.electric i)))=0 := by
      apply Subtype.ext; apply Germ.coe_eq.mpr
      exact (Treelabs.SeedGauss.seed_gauss n y).mono fun p hp => hp.2
    have hh (i : Axis) : D i.succ 0 = -u (.electric i) := it i
    rw [Fin.sum_univ_succ,show D 0 0=0 from t0,Fin.sum_univ_three]
    simp only [coordD,coordinate,Fin.cases_zero,Fin.cases_succ,d_zero,hh,d_neg,zero_add]
    unfold tri at Gauss; linear_combination -Gauss
  · have hh (a b : Axis) : D a.succ b.succ = spatialDensity u a b := ij a b
    have e : d dt (u (.electric j)) = -tri (fun a : Axis => d (sp a) (spatialDensity u a j)) :=
      evolution n y (.electric j)
    rw [Fin.sum_univ_succ,show D 0 j.succ=u (.electric j) from ti j,Fin.sum_univ_three]
    simp only [hh,coordD,coordinate,Fin.cases_zero,Fin.cases_succ,e,tri,neg_add_cancel]
end Treelabs.MaxwellField
