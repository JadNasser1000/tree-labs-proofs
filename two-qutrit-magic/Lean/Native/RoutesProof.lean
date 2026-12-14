import Base
open Finset
open R3.Magic R3.Magic.Certificate
namespace Q6
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem transfer (P : Cnt → Prop) (h : ∀ p ∈ R4.counts Degree.points 10, P p.1)
    (w : Word 10) : P (Certificate.multiplicity w) := by
  classical
  let test (m : Cnt) : ℤ := if P m then 0 else 1
  have he : ((R4.counts Degree.points 10).map fun p => p.2 * test p.1).sum = 0 := by
    have t := List.map_congr_left (l := R4.counts Degree.points 10)
      (f := fun p => p.2 * test p.1) (g := fun _ => (0:ℤ))
      (fun p hp => by simp [test,h p hp])
    rw [t,List.sum_map_zero]
  rw [R4.counts_eq,← degreeSum,degreeSum_eq] at he
  have hn (v : Word 10) (_ : v ∈ univ) : 0 ≤ test (Certificate.multiplicity v) := by
    unfold test
    split <;> decide
  have hw := (sum_eq_zero_iff_of_nonneg hn).mp he w (mem_univ w)
  simpa [test] using hw

theorem codeMem (w : Word 10) : enc w ∈ (codeList 10).map Prod.fst := by
  rw [← encoded]
  apply transfer (fun m => code m ∈ (codeList 10).map Prod.fst) _ w
  intro p h
  simp only [codeList,List.map_map]
  exact List.mem_map.mpr ⟨p,h,rfl⟩

theorem colors (h : classes = true) (w : Word 10) :
    color (enc w) = R4.label (Certificate.multiplicity w) := by
  rw [← encoded]
  apply transfer (fun m => color (code m) = R4.label m) _ w
  intro p hp
  exact eq_of_beq ((List.all_eq_true.mp h) p hp)

theorem same (d : Table) (s : ByteArray) (l : List ℕ)
    (h : complete s d l = true) (a b : ℕ) (ha : a ∈ l) (hb : b ∈ l)
    (he : color a = color b) : look s d a b = true := by
  have v := List.all_eq_true.mp h a ha
  have u : (Array.ofFn (group l))[(color a).val]?.getD [] = group l (color a) := by
    rw [Array.getD_getElem?,dif_pos (by simp),Array.getElem_ofFn]
  rw [u] at v
  apply List.all_eq_true.mp v
  exact List.mem_map.mpr ⟨(color b,b),List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨b,hb,rfl⟩,by simp [he]⟩,rfl⟩

theorem legal (s : ByteArray) (d : Table) (hc : classes = true)
    (hf : ∀ g : Fin 729, affineTest (image g) = true)
    (h : complete s d ((codeList 10).map Prod.fst) = true) : (routes s d).Legal := by
  intro a b
  simp only [Routes.legal,routes,encoded,tag]
  by_cases e : color (enc a) = color (enc b)
  · have p := same d s _ h _ _ (codeMem a) (codeMem b) e
    simp only [if_pos e,hf,Bool.true_and,decide_eq_true_eq]
    simp only [look,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at p
    exact p.imp (fun j => ⟨separate j.1,separate j.2⟩)
                (fun j => ⟨separate j.1,separate j.2⟩)
  · simp only [if_neg e,decide_eq_true_eq]
    intro t
    apply e
    rw [colors hc,colors hc]
    unfold R4.label
    simp only [t]

theorem valid (s : ByteArray) (d : Table) (h : reps s d = true) :
    (routes s d).validRep = true := by
  simp only [Routes.validRep,routes,encoded,Compute.allFin_iff,decide_eq_true_eq]
  simpa only [reps,Compute.allFin_iff,beq_iff_eq] using h

theorem n_eq (s : ByteArray) (d : Table) :
    vec (norms d (codeList 10)) = (routes s d).normCoeff := by
  rw [← R4.norm_eq]
  have h : norms d (codeList 10) = R4.normItems (routes s d) := by
    simp only [norms,codeList,R4.normItems,routes,List.map_map,Function.comp_def]
  rw [h]
  rfl

theorem h_eq (s : ByteArray) (d : Table) :
    vec (obj d quadList (codeList 6)) = (routes s d).objCoeff := by
  rw [← R4.obj_eq]
  have h : obj d quadList (codeList 6) = R4.objItems (routes s d) := by
    simp only [obj,quadList,codeList,R4.objItems,routes,List.flatMap_assoc,List.flatMap_map,
      List.map_map,Function.comp_def,plus]
  rw [h]
  rfl
end Q6
