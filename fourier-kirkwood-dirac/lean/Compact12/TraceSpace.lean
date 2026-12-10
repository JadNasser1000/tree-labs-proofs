module
public import Compact12.Schatten
public import Compact12.NuclearHS
public import Mathlib.Analysis.Convex.Combination
@[expose] public section
noncomputable section
open Set Filter InnerProductSpace MeasureTheory
open scoped Topology Classical
namespace Spriet.Compact12
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open Eq12
omit [CompleteSpace E] in
theorem cost_zero : (0 : ℝ) ∈ nuclearCosts (0 : E →L[ℂ] E) := by
  exact ⟨Fin 0,inferInstance,0,0,by simp,by simp,by simp⟩

omit [CompleteSpace E] in
theorem cost_add {S T : E →L[ℂ] E} {s t : ℝ} (hs : s ∈ nuclearCosts S) (ht : t ∈ nuclearCosts T) :
    s+t ∈ nuclearCosts (S+T) := by
  obtain ⟨I,_,u,v,hc,hr,rfl⟩ := hs
  obtain ⟨J,_,p,q,hd,he,rfl⟩ := ht
  let x : I ⊕ J → E := Sum.elim u p
  let y : I ⊕ J → E := Sum.elim v q
  have h₁ : HasSum (fun i => ‖x i‖*‖y i‖) _ := HasSum.sum (f := fun i => ‖x i‖*‖y i‖) hc.hasSum hd.hasSum
  exact ⟨I ⊕ J,inferInstance,x,y,h₁.summable,HasSum.sum (f := fun i => rankOne ℂ (x i) (y i)) hr he,h₁.tsum_eq.symm⟩

omit [CompleteSpace E] in
theorem cost_smul {T : E →L[ℂ] E} {t : ℝ} (ht : t ∈ nuclearCosts T) (c : ℝ) :
    ‖c‖*t ∈ nuclearCosts (c • T) := by
  obtain ⟨I,_,u,v,hc,hr,rfl⟩ := ht
  have hc' : HasSum (fun i => ‖c • u i‖*‖v i‖) (‖c‖ * ∑' i, ‖u i‖*‖v i‖) := by
    simpa only [norm_smul,mul_assoc] using hc.hasSum.mul_left ‖c‖
  have hr' := hr.const_smul c
  have eq (i : I) : c • rankOne ℂ (u i) (v i) = rankOne ℂ (c • u i) (v i) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [smul_apply,rankOne_apply,smul_comm c]
  simp only [eq] at hr'
  exact ⟨I,inferInstance,fun i => c • u i,v,hc'.summable,hr',hc'.tsum_eq.symm⟩

omit [CompleteSpace E] in
theorem nuclear_triangle (S T : E →L[ℂ] E) (hs : (nuclearCosts S).Nonempty) (ht : (nuclearCosts T).Nonempty) :
    nuclearNorm (S+T) ≤ nuclearNorm S + nuclearNorm T := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s,hs',ls⟩ := exists_lt_of_csInf_lt hs (show nuclearNorm S < nuclearNorm S + ε/2 by linarith)
  obtain ⟨t,ht',lt'⟩ := exists_lt_of_csInf_lt ht (show nuclearNorm T < nuclearNorm T + ε/2 by linarith)
  exact (csInf_le ⟨0,nuclear_costs_nonneg _⟩ (cost_add hs' ht')).trans (by linarith)

omit [CompleteSpace E] in
theorem nuclear_neg (T : E →L[ℂ] E) (ht : (nuclearCosts T).Nonempty) : nuclearNorm (-T) = nuclearNorm T := by
  have f (S : E →L[ℂ] E) {s : ℝ} (h : s ∈ nuclearCosts S) : s ∈ nuclearCosts (-S) := by
    simpa using cost_smul h (-1)
  have sub (S : E →L[ℂ] E) (h : (nuclearCosts S).Nonempty) : nuclearNorm (-S) ≤ nuclearNorm S :=
    le_csInf h fun _ hc => csInf_le ⟨0,nuclear_costs_nonneg _⟩ (f S hc)
  exact le_antisymm (sub T ht) (by simpa only [neg_neg] using sub (-T) (ht.imp (fun _ h => f T h)))

variable (E) in
def traceSubmodule : Submodule ℝ (E →L[ℂ] E) where
  carrier := {T | (nuclearCosts T).Nonempty}
  zero_mem' := ⟨0,cost_zero⟩
  add_mem' := by rintro _ _ ⟨s,hs⟩ ⟨t,ht⟩; exact ⟨_,cost_add hs ht⟩
  smul_mem' := by rintro c _ ⟨t,ht⟩; exact ⟨_,cost_smul ht c⟩

/-- Trace-class bounded operators, with their own trace-norm topology. -/
def TraceOperator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :=
  ↥(traceSubmodule E)

instance traceAddCommGroup : AddCommGroup (TraceOperator E) := inferInstanceAs (AddCommGroup (traceSubmodule E))
instance traceModule : Module ℝ (TraceOperator E) := inferInstanceAs (Module ℝ (traceSubmodule E))

def op : TraceOperator E →ₗ[ℝ] (E →L[ℂ] E) := (traceSubmodule E).subtype
theorem op_injective : Function.Injective (op (E := E)) := (traceSubmodule E).subtype_injective
theorem op_nuclear (A : TraceOperator E) : (nuclearCosts (op A)).Nonempty := A.2

def packTrace (A : E →L[ℂ] E) (h : (nuclearCosts A).Nonempty) : TraceOperator E := ⟨A,h⟩

def traceGroupNorm : AddGroupNorm (TraceOperator E) where
  toFun T := nuclearNorm (op T)
  map_zero' := le_antisymm (csInf_le ⟨0,nuclear_costs_nonneg _⟩ cost_zero) (Real.sInf_nonneg (nuclear_costs_nonneg _))
  add_le' A B := nuclear_triangle _ _ (op_nuclear A) (op_nuclear B)
  neg' A := nuclear_neg _ (op_nuclear A)
  eq_zero_of_map_eq_zero' A h := by
    apply op_injective
    rw [map_zero,← norm_eq_zero]
    exact le_antisymm ((opNorm_le_nuclearNorm (op_nuclear A)).trans h.le) (norm_nonneg _)

instance traceNormedAddCommGroup : NormedAddCommGroup (TraceOperator E) := traceGroupNorm.toNormedAddCommGroup

theorem norm_traceOperator (T : TraceOperator E) : ‖T‖ = nuclearNorm (op T) := rfl

instance traceNormedSpace : NormedSpace ℝ (TraceOperator E) where
  norm_smul_le a A := by
    by_cases h : a = 0
    · simp [h]
    have ha := norm_pos_iff.mpr h
    rw [mul_comm,← div_le_iff₀ ha]
    apply le_csInf (op_nuclear A)
    intro t ht
    apply (div_le_iff₀ ha).mpr
    rw [mul_comm,norm_traceOperator,map_smul]
    exact csInf_le ⟨0,nuclear_costs_nonneg _⟩ (cost_smul ht a)

theorem norm_traceOperator_schatten {B : Type*} [Countable B] (b : HilbertBasis B ℂ E) (T : TraceOperator E) :
    ‖T‖ = schattenOne b (op T) := nuclearNorm_eq_schattenOne b _ ((traceClass_iff_nuclear b _).mpr (op_nuclear T))

def traceToOp : TraceOperator E →L[ℝ] (E →L[ℂ] E) :=
  op.mkContinuous 1 (fun A => (opNorm_le_nuclearNorm (op_nuclear A)).trans_eq (one_mul ‖A‖).symm)

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m]
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

def hsRep (A : TraceOperator (Lp ℂ 2 m)) : HSOperators m b :=
  kernelIsometry b (nuclear_kernel (op_nuclear A).choose_spec).choose

theorem underlying_hsRep (A : TraceOperator (Lp ℂ 2 m)) : hsUnderlying b (hsRep b A) = op A :=
  (kernelIsometry_underlying b _).trans (nuclear_kernel (op_nuclear A).choose_spec).choose_spec.1

theorem hsRep_unique {A : TraceOperator (Lp ℂ 2 m)} {H : HSOperators m b} (h : hsUnderlying b H = op A) : H = hsRep b A :=
  Subtype.ext (h.trans (underlying_hsRep b A).symm)

def traceToHS : TraceOperator (Lp ℂ 2 m) →L[ℝ] HSOperators m b :=
  let L : TraceOperator (Lp ℂ 2 m) →ₗ[ℝ] HSOperators m b := {
    toFun := hsRep b
    map_add' := fun x y => Eq.symm (hsRep_unique b (by
      change hsUnderlying b (hsRep b x) + hsUnderlying b (hsRep b y) = _
      rw [underlying_hsRep,underlying_hsRep,map_add]))
    map_smul' := fun c x => Eq.symm (hsRep_unique b (by
      change c • hsUnderlying b (hsRep b x) = _
      rw [underlying_hsRep,map_smul])) }
  L.mkContinuous 1 (fun A => (hs_le_nuclear b _ ((underlying_hsRep b A).symm ▸ op_nuclear A)).trans_eq
    (by rw [one_mul,norm_traceOperator]; exact congrArg nuclearNorm (underlying_hsRep b A)))

end Spriet.Compact12
