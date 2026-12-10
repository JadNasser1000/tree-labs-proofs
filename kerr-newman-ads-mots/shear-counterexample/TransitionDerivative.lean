import BackgroundOverlap
noncomputable section
namespace Treelabs.TransitionDerivative
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedTime Treelabs.SeedCharts
open Treelabs.GermPullback Treelabs.InversionGerm Treelabs.BackgroundOverlap Treelabs.CollarFields Treelabs.Nagumo
open Treelabs.GermConstraints Filter
open scoped Topology Matrix BigOperators
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
def angular (i : I) : Index := i.succ.succ
private theorem baseLin (y : I → ℝ) (p : Event) :
    HasFDerivAt (fun p : Event => shiftX y p.2)
      (angularMap.comp (ContinuousLinearMap.snd ℂ ℂ X)) p :=
  ((angularMap.comp (ContinuousLinearMap.snd ℂ ℂ X)).hasFDerivAt).const_add (embed y)
private theorem inversion_derivative (z : Point) (hz : t z≠0) (i j : I) :
    fderiv ℂ invert z (axis j) i=jac z i j := by
  have lin : HasDerivAt (fun s : ℂ => z+s • axis j) (axis j) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const (axis j)).const_add z
  have a : HasFDerivAt invert (fderiv ℂ invert z) (z+(0:ℂ) • axis j) := by
    simpa using (analytic_inversion _ hz).differentiableAt.hasFDerivAt
  have b : HasDerivAt (fun s : ℂ => invert (z+s • axis j)) (fderiv ℂ invert z (axis j)) 0 := HasFDerivAt.comp_hasDerivAt (l := invert) (f := fun s : ℂ => z+s • axis j) 0 a lin
  have c : HasDerivAt (fun s : ℂ => invert (z+s • axis j) i) (fderiv ℂ invert z (axis j) i) 0 :=
    (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0 b
  exact c.unique (jacobian_inversion z hz i j)
private def xlin := angularMap.comp (ContinuousLinearMap.snd ℂ ℂ X)
private theorem ang_dir (i : I) : xlin (coordinate (angular i))=axis i := by
  funext j; fin_cases i <;> fin_cases j <;> rfl
private theorem t_dir : xlin dt=0 := by funext j; fin_cases j <;> rfl
private theorem r_dir : xlin (sp 0)=0 := by funext j; fin_cases j <;> rfl
private theorem coord (y : I → ℝ) (hu : t (embed y)≠0) (j b : Index) :
    let m := transition y hu
    m.jacobian b j=
    Fin.cases ((GermPullback.Map.component 0) (coordinate j) |> scalar)
      (Fin.cases ((GermPullback.Map.component 1) (coordinate j) |> scalar)
        (fun i : I => Fin.cases 0 (Fin.cases 0 (fun k : I => J y hu i k)) j)) b := by
  let m := transition y hu
  have cl (L : Event →L[ℂ] ℂ) : d (coordinate j) (ofFun L (L.analyticAt 0))=scalar (L (coordinate j)) := by
    apply Subtype.ext; apply Germ.coe_eq.mpr; apply Eventually.of_forall; intro p
    exact congrArg (fun l : Event →L[ℂ] ℂ => l (coordinate j)) (L.hasFDerivAt (x := p)).fderiv
  refine Fin.cases ?_ (fun l => ?_) b
  · exact cl (Map.component 0)
  refine Fin.cases ?_ (fun i => ?_) l
  · exact cl (Map.component 1)
  let pos := fun p : Event => shiftX y p.2
  have an : AnalyticAt ℂ t (pos 0) :=
    (((ContinuousLinearMap.proj 0 : Point →L[ℂ] ℂ).analyticAt _).pow 2).add
      (((ContinuousLinearMap.proj 1 : Point →L[ℂ] ℂ).analyticAt _).pow 2)
  have ok := (an.continuousAt.comp (baseLin y 0).continuousAt).eventually_ne
    (show t (pos 0)≠0 by simpa [pos,shiftX,shift] using hu)
  let f := fun p : Event => (invert (pos p)-invert (embed y)) i
  have hv (p : Event) (hp : t (pos p)≠0) (k : Index) :
      diff (coordinate k) f p=fderiv ℂ invert (pos p) (xlin (coordinate k)) i := by
    let L := (fderiv ℂ invert (pos p)).comp xlin
    have h : HasFDerivAt (fun p => invert (pos p)-invert (embed y)) L p :=
      (((analytic_inversion _ hp).differentiableAt.hasFDerivAt).comp p (baseLin y p)).sub_const _
    exact congrArg (fun l : Event →L[ℂ] ℂ => l (coordinate k))
      (((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).hasFDerivAt.comp p h).fderiv)
  refine Fin.cases ?_ (fun a => ?_) j
  · apply Subtype.ext; apply Germ.coe_eq.mpr
    filter_upwards [ok] with p hp
    change diff (coordinate 0) f p=0; rw [hv p hp 0,show xlin (coordinate 0)=0 from t_dir,map_zero]; rfl
  refine Fin.cases ?_ (fun a => ?_) a
  · apply Subtype.ext; apply Germ.coe_eq.mpr
    filter_upwards [ok] with p hp
    change diff (coordinate 1) f p=0; rw [hv p hp 1,show xlin (coordinate 1)=0 from r_dir,map_zero]; rfl
  · apply Subtype.ext; apply Germ.coe_eq.mpr
    filter_upwards [ok] with p hp
    change diff (coordinate (angular a)) f p=jac (pos p) i a
    rw [hv p hp,ang_dir,inversion_derivative _ hp]
private theorem split4 (f : Index → A) : (∑ k,f k)=f 0+f 1+∑ i : I, f (angular i) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]; exact (add_assoc ..).symm
theorem transverse (y : I → ℝ) (hu : t (embed y)≠0) (a : A) :
    let h := (transition y hu).pull
    d dt (h a)=h (d dt a) ∧ dr (h a)=h (dr a) := by
  let m := transition y hu
  have e (j : Index) := (m.chain a j).trans (split4 _)
  have c := coord y hu
  constructor
  · change coordD 0 (m.pull a)=_
    rw [e]; dsimp only [m]; simp only [c,angular,Fin.cases_zero,Fin.cases_succ,show scalar (Map.component 0 (coordinate 0))=1 from rfl,
      show scalar (Map.component 1 (coordinate 0))=0 from rfl,zero_mul,one_mul,Finset.sum_const_zero,add_zero]
    change _+0*_= _; rw [zero_mul,add_zero]; rfl
  · change coordD 1 (m.pull a)=_
    rw [e]; dsimp only [m]; simp only [c,angular,Fin.cases_zero,Fin.cases_succ,show scalar (Map.component 0 (coordinate 1))=0 from rfl,
      show scalar (Map.component 1 (coordinate 1))=1 from rfl,zero_mul,one_mul,Finset.sum_const_zero,zero_add,add_zero]
    change 1*m.pull (coordD 1 a)+(∑ i : I, 0*m.pull (coordD (angular i) a))= _
    simp only [one_mul,zero_mul,Finset.sum_const_zero,add_zero]; rfl
theorem angular_chain (y : I → ℝ) (hu : t (embed y)≠0) (a : A) (i : I) :
    let h := (transition y hu).pull
    da i (h a)=∑ k, J y hu k i*h (da k a) := by
  let m := transition y hu
  change coordD (angular i) (m.pull a)=_
  rw [m.chain,split4]; dsimp only [m]
  simp only [coord,angular,Fin.cases_succ,show scalar (Map.component 0 (coordinate i.succ.succ))=0 from rfl,
    show scalar (Map.component 1 (coordinate i.succ.succ))=0 by fin_cases i <;> rfl,
    zero_mul,zero_add]
  change 0*_+0*_+(∑ k, J y hu k i*m.pull (da k a))=_
  simp only [zero_mul,zero_add]; rfl
theorem jac_entry (y : I → ℝ) (hu : t (embed y)≠0) (a i : I) :
    da i ((transition y hu).entry (angular a))=J y hu a i :=
  coord y hu (angular i) (angular a)
theorem jac_mixed (y : I → ℝ) (hu : t (embed y)≠0) (a i j : I) :
    da i (J y hu a j)=da j (J y hu a i) := by
  rw [← jac_entry,← jac_entry]; exact commute .. 
theorem jac_radial (y : I → ℝ) (hu : t (embed y)≠0) (a j : I) : dr (J y hu a j)=0 := by
  let f := (transition y hu).entry (angular a)
  have e : dr f=0 := coord y hu 1 (angular a)
  rw [← jac_entry]; change dr (da j f)=0
  exact (commute (sp 0) (sp j.succ) f).trans ((congrArg (da j) e).trans (d_zero _))
end Treelabs.TransitionDerivative
