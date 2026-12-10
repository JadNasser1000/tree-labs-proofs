import CollarFields
noncomputable section
namespace Treelabs.GermPullback
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.GermConstraints Treelabs.Curvature Treelabs.SeedTime Filter
open scoped Topology BigOperators Matrix
/-- A centered analytic coordinate map. -/
structure Map where
  f : Event → Event
  center : f 0=0
  analytic : AnalyticAt ℂ f 0
namespace Map
variable (m : Map)
theorem tends : Tendsto m.f (𝓝 0) (𝓝 0) := by simpa only [m.center] using m.analytic.continuousAt.tendsto
private def raw (a : Raw) : Raw := Germ.map' (fun f => f ∘ m.f) (fun _ _ h => h.comp_tendsto m.tends) a
private def field (a : A) : A := ⟨m.raw a.1,by
  obtain ⟨a,ha⟩ := a
  induction a using Germ.inductionOn with | _ f =>
  have h : AnalyticAt ℂ f (m.f 0) := by rw [m.center]; exact ha
  exact h.comp m.analytic⟩
def pull : A →+* A where
  toFun := m.field
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by obtain ⟨_,_,rfl⟩ := represented a; obtain ⟨_,_,rfl⟩ := represented b; rfl
  map_mul' a b := by obtain ⟨_,_,rfl⟩ := represented a; obtain ⟨_,_,rfl⟩ := represented b; rfl
theorem scalar_pull (c : ℂ) : m.pull (scalar c)=scalar c := rfl
def component : Index → Event →L[ℂ] ℂ := Fin.cases (ContinuousLinearMap.fst ℂ ℂ X) fun j =>
  (ContinuousLinearMap.proj j : X →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ ℂ X)
def entry (a : Index) := ofFun ((component a) ∘ m.f) (((component a).analyticAt _).comp m.analytic)
def jacobian (a j : Index) := coordD j (m.entry a)
private theorem resolution (v : Event) : (∑ a : Index, component a v • coordinate a)=v := by
  rw [Fin.sum_univ_succ]
  apply Prod.ext
  · simp [component,coordinate,dt,sp,Fin.sum_univ_three]
  · funext i; fin_cases i <;> simp [component,coordinate,dt,sp,Fin.sum_univ_three,Treelabs.TimeChart.axis]
theorem chain (a : A) (j : Index) :
    coordD j (m.pull a)=∑ b, m.jacobian b j*m.pull (coordD b a) := by
  obtain ⟨f,hf,rfl⟩ := represented a
  have reg (b : Index) := analytic_diff (coordinate j) (show AnalyticAt ℂ ((component b) ∘ m.f) 0 from
    ((component b).analyticAt _).comp m.analytic)
  have hr (b : Index) := ((show AnalyticAt ℂ (diff (coordinate b) f) (m.f 0) by
    rw [m.center]; exact analytic_diff _ hf).comp m.analytic)
  let L (p : Event) := fderiv ℂ m.f p (coordinate j)
  let term (b : Index) (p : Event) :=
    diff (coordinate j) ((component b) ∘ m.f) p*diff (coordinate b) f (m.f p)
  have sm (S : Finset Index) :
      (∑ b ∈ S,m.jacobian b j*m.pull (coordD b (ofFun f hf)))=
      ofFun (fun p => ∑ b ∈ S,term b p)
        (by simpa only [← Finset.sum_apply] using (Finset.analyticAt_sum S (f := term) (fun b _ => (reg b).mul (hr b)))) := by
    induction S using Finset.induction_on with
    | empty => simp; rfl
    | insert b S hb hi =>
      simp only [Finset.sum_insert hb,hi]; rfl
  rw [sm]
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [m.analytic.eventually_analyticAt,m.tends hf.eventually_analyticAt] with p hm h
  have coeff (b : Index) : diff (coordinate j) ((component b) ∘ m.f) p=component b (L p) :=
    congrArg (fun l : Event →L[ℂ] ℂ => l (coordinate j))
      (((component b).hasFDerivAt.comp p hm.differentiableAt.hasFDerivAt).fderiv)
  change fderiv ℂ (f ∘ m.f) p (coordinate j)=∑ b,term b p
  rw [(h.differentiableAt.hasFDerivAt.comp p hm.differentiableAt.hasFDerivAt).fderiv]
  change fderiv ℂ f (m.f p) (L p)=_
  conv_lhs => rw [← resolution (L p)]
  simp only [map_sum,map_smul,smul_eq_mul,term,coeff]; rfl
end Map

def exchangeL : Event →L[ℂ] Event :=
  let fst := ContinuousLinearMap.fst ℂ ℂ X
  let snd := ContinuousLinearMap.snd ℂ ℂ X
  ((ContinuousLinearMap.proj 0 : X →L[ℂ] ℂ).comp snd).prod
    (ContinuousLinearMap.pi (Fin.cases fst (fun j : Fin 2 => (ContinuousLinearMap.proj j.succ : X →L[ℂ] ℂ).comp snd)))
def exchange : Map := ⟨exchangeL,map_zero _,exchangeL.analyticAt 0⟩
theorem involution (a : A) : exchange.pull (exchange.pull a)=a := by
  obtain ⟨f,hf,rfl⟩ := represented a
  apply Subtype.ext; apply Germ.coe_eq.mpr
  apply Eventually.of_forall; intro p
  change f (exchangeL (exchangeL p))=f p
  apply congrArg f; apply Prod.ext
  · rfl
  · funext i; fin_cases i <;> rfl
theorem linear_chain (v : Event) (a : A) : d v (exchange.pull a)=exchange.pull (d (exchangeL v) a) := by
  obtain ⟨f,hf,rfl⟩ := represented a
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [exchange.tends hf.eventually_analyticAt] with p h
  exact congrArg (fun l : Event →L[ℂ] ℂ => l v)
    (h.differentiableAt.hasFDerivAt.comp p exchangeL.hasFDerivAt).fderiv
theorem ex_time : exchangeL dt=sp 0 := by
  apply Prod.ext
  · rfl
  · funext i; fin_cases i <;> rfl
theorem ex_ang (i : Fin 2) : exchangeL (sp i.succ)=sp i.succ := by
  apply Prod.ext; · fin_cases i <;> rfl
  · funext j; fin_cases i <;> fin_cases j <;> rfl
end Treelabs.GermPullback
