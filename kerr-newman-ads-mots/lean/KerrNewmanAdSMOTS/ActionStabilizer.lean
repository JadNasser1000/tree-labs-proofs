module
public import KerrNewmanAdSMOTS.ActionRigidity
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! At every regular point of an area-preserving periodic plane action,
the stabilizer of that point equals the kernel of the action. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.ActionLinearization.PlaneAction
open Set Filter Function AreaAction
open PoleTensors (Plane)
open scoped Topology ContDiff
variable (A : PlaneAction)
def generator (p : Plane) := deriv (fun s : ℝ => A.flow (p,s)) 0

private theorem time_d (p : Plane) : HasDerivAt (fun s : ℝ => A.flow (p,s)) (A.generator p) 0 :=
  (A.smooth.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun s : ℝ => (p,s))) |>.differentiable (by decide) 0).hasDerivAt

private theorem slice_smooth (t : ℝ) : ContDiff ℝ ∞ (fun x => A.flow (x,t)) :=
  A.smooth.comp (contDiff_id.prodMk contDiff_const)

private theorem fixes_generator {p : Plane} {t : ℝ} (fix : A.flow (p,t)=p) :
    fderiv ℝ (fun x => A.flow (x,t)) p (A.generator p)=A.generator p := by
  have dt := ((A.slice_smooth t).differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 (A.time_d p) (A.identity p).symm
  have eq : (fun x => A.flow (x,t)) ∘ (fun u : ℝ => A.flow (p,u))=(fun u : ℝ => A.flow (p,u)) := by
    funext u; change A.flow (A.flow (p,u),t)=A.flow (p,u)
    rw [A.compose,add_comm t u,← A.compose,fix]
  rw [eq] at dt; exact dt.unique (A.time_d p)

private def stabilizer (p : Plane) : AddSubgroup ℝ where
  carrier := {t | A.flow (p,t)=p}
  zero_mem' := A.identity _
  add_mem' := fun {t s} ht hs => by change A.flow (p,t+s)=p; rw [← A.compose,hs,ht]
  neg_mem' := fun {t} ht => by
    change A.flow (p,-t)=p; conv => lhs; rw [← (show A.flow (p,t)=p from ht)]
    rw [A.compose,neg_add_cancel,A.identity]

private theorem rational_time {p : Plane} {t : ℝ} (fix : A.flow (p,t)=p) (reg : A.generator p≠0) :
    ∃ r : ℚ, (r:ℝ)=t := by
  by_contra irrational
  have irr : Irrational (t/1) := by simpa [Irrational] using irrational
  have contains : AddSubgroup.closure {t,1} ≤ A.stabilizer p := by
    rw [AddSubgroup.closure_le, pair_subset_iff]
    refine ⟨fix,?_⟩
    change A.flow (p,1)=p
    exact (show A.flow (p,1)=A.flow (p,0) by simpa using A.periodic p 0).trans (A.identity p)
  have dense := (dense_addSubgroupClosure_pair_iff.mpr irr).mono (show
    (AddSubgroup.closure {t,1} : Set ℝ) ⊆ (A.stabilizer p : Set ℝ) from contains)
  have closed : IsClosed (A.stabilizer p : Set ℝ) := isClosed_eq
    (A.smooth.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
  have all : (A.stabilizer p : Set ℝ)=univ := by rw [← closed.closure_eq,dense.closure_eq]
  have eq : (fun u : ℝ => A.flow (p,u))=fun _ => p := funext (fun u =>
    (show u∈A.stabilizer p by rw [← SetLike.mem_coe,all]; trivial))
  exact reg (by unfold generator; rw [eq]; simp)

theorem regular_stabilizer {p : Plane} {t : ℝ} (fix : A.flow (p,t)=p) (reg : A.generator p≠0)
    (area : ∀ u v, wedge (fderiv ℝ (fun x => A.flow (x,t)) p u)
      (fderiv ℝ (fun x => A.flow (x,t)) p v)=wedge u v) :
    ∀ x, A.flow (x,t)=x := by
  obtain ⟨r,rt⟩ := A.rational_time fix reg
  let f (x : Plane) := A.flow (x,t)
  have iter (i : ℕ) (x : Plane) : f^[i] x=A.flow (x,(i:ℝ)*t) := by
    induction i with
    | zero => simp [A.identity]
    | succ i ih => rw [iterate_succ_apply',ih]; unfold f; rw [A.compose,Nat.cast_succ,add_mul,one_mul,add_comm]
  have period : (r.den:ℝ)*t=r.num := by rw [← rt,Rat.cast_def]; field_simp
  have order : f^[r.den]=id := by
    funext x; rw [iter,period]
    have h := (A.periodic x).int_mul_eq r.num
    exact (show A.flow (x,(r.num:ℝ))=A.flow (x,0) by simpa using h).trans (A.identity x)
  exact congrFun (ActionRigidity.finite_order_area ((A.slice_smooth t).of_le (by simp))
    r.den_pos order fix reg (A.fixes_generator fix) area)

end KerrNewmanAdSMOTS.ActionLinearization.PlaneAction
