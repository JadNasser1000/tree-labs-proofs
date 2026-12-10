module
public import BellCutoff.CylinderSpan
public import BellCutoff.ManyAlice
public import BellCutoff.Realize
@[expose] public section
namespace BellCutoff.ManyAlice
open Partition Coordinates Realize
open Five (Mat Projector born)
noncomputable section
variable {n a : Nat}
abbrev ESpace (n a : Nat) := Space (X n) (Label a) (Cell n a)
local instance : DecidableEq (Cell n a) := Classical.decEq _

def code (a : Nat) : A a ≃ Option (Label a) := finSuccEquiv (a+1)

private theorem zero_ne_one (a : Nat) : (0:A a) ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp at this

theorem measurement (i : X n) : Outcomes.Measurement (alice (a:=a) i) := by
  have h01 := zero_ne_one a
  have tail (z : A a) (h : z≠0) (k : z≠1) : alice i z = 0 := by
    simp [alice,h,k]
  have sum : ∑ z, alice (a:=a) i z = alice i (0:A a) + alice i (1:A a) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0,1} : Finset (A a))) (fun j _ hj => by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj; exact tail _ hj.1 hj.2)]
    simp [h01]
  have pr (z : A a) : Projector (alice i z) := by
    unfold alice; split_ifs <;> decide +kernel
  refine ⟨pr,?_,?_⟩
  · rw [sum]; unfold alice; simp only [h01.symm,↓reduceIte]; split_ifs <;> decide +kernel
  · intro z w h
    unfold alice
    split_ifs <;> first | decide +kernel | simp_all

theorem bob_effect (c : Cell n a) : Projector (bob c) := by
  unfold bob; split_ifs <;> decide +kernel

def jointMiss (c : Cell n a) (i : X n) : ESpace n a →ₗ[ℝ] ℝ :=
  match prescribed c i with
  | none => 0
  | some z => atCoord (some c) none - entry (some c) i (code a z)

def separator (n a : Nat) : ESpace n a →ₗ[ℝ] ℝ :=
  atCoord none none - ∑ c, (atCoord (some c) none - ∑ i, jointMiss c i)

theorem prescribed_eq (c : Cell n a) (i : X n) : prescribed c i =
    if i ∈ fixed c then some (base c i) else none := by
  cases c with
  | inl j => by_cases h : i=j <;> simp [prescribed,fixed,base,line,h]
  | inr p => simp [prescribed,fixed,base]

theorem on_vertex (s : StringOf n a) (b : Cell n a → Bool) :
    separator n a (vertex (encoded s) b) = 1 + ∑ c, if b c then ell c s else 0 := by
  classical
  have eq (c : Cell n a) (i : X n) :
      jointMiss c i (vertex (encoded s) b) = Coordinates.bob b (some c) *
        (if i ∈ fixed c then (if s i=base c i then 0 else 1) else 0) := by
    rw [jointMiss,prescribed_eq]
    by_cases hi : i ∈ fixed c <;> by_cases hz : s i=base c i <;>
      simp [hi,hz,at_eval,entry_vertex,Coordinates.vertex,Coordinates.alice,encoded,code]
  simp only [separator,LinearMap.sub_apply,LinearMap.sum_apply,at_eval,eq]
  change 1*1 - ∑ c, (Coordinates.bob b (some c)*1 - _) = _
  have count (c : Cell n a) : (∑ i, if i ∈ fixed c then (if s i=base c i then (0:ℝ) else 1) else 0) = errors c s := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,errors_real]
  simp only [mul_one,← Finset.mul_sum,count]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro c _
  cases h : b c <;> simp [Coordinates.bob,h,ell]

theorem best_sum (s : StringOf n a) : ∑ c, (if Saturation.best ell s c then ell c s else 0) = -1 := by
  classical
  obtain ⟨c,hc,uniq⟩ := unique_cell s
  rw [Finset.sum_eq_single c]
  · simp [ell,Saturation.best,hc]
  · intro b _ hb
    have ne : errors b s ≠ 0 := fun h => hb (uniq b h)
    have pos : (1:ℝ) ≤ errors b s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
    simp [Saturation.best,ell,not_lt.mpr (sub_nonneg.mpr pos)]
  · simp

theorem tight (x : StringOf n a × Option (Cell n a)) :
    separator n a (vertex (saturator x).1 (saturator x).2) = 0 := by
  rcases x with ⟨s,j⟩
  change separator n a (vertex (encoded s) (reply s j)) = 0
  rw [on_vertex]
  have same (c) : (if reply s j c then ell c s else 0) =
      (if Saturation.best ell s c then ell c s else 0) := by
    cases j with
    | none => rfl
    | some y => by_cases he : ell y s=0 <;> by_cases hy : c=y <;>
        simp [reply,he,hy,Function.update_of_ne]
  simp_rw [same]; rw [best_sum]; ring

theorem bound (s : X n → Option (Label a)) (b : Cell n a → Bool) :
    0 ≤ separator n a (vertex s b) := by
  let t (i : X n) : A a := (code a).symm (s i)
  have e : encoded t = s := funext fun i => (code a).apply_symm_apply (s i)
  rw [← e,on_vertex]
  have le := local_bound t b
  have castTerm (c : Cell n a) : (summand t b c : ℝ) = -(if b c then ell c t else 0) := by
    cases h : b c <;> simp [h,summand,ell]
  have le' : (∑ c, (summand t b c : ℝ)) ≤ 1 := by exact_mod_cast le
  simp_rw [castTerm] at le'; rw [Finset.sum_neg_distrib] at le'; linarith

def witness (n a : Nat) : ESpace n a := block (code a) alice bob

theorem violation (n a : Nat) : separator n a (witness n a) < 0 := by
  have per (c : Cell n a) (i : X n) :
      jointMiss c i (witness n a) = (miss c (bob c) i : ℝ) := by
    cases he : prescribed c i <;>
      simp [jointMiss,miss,he,witness,at_eval,entry_block (code a) alice bob measurement,block]
  have hc (c : Cell n a) : atCoord (some c) none (witness n a) -
      ∑ i, jointMiss c i (witness n a) = (cellScore c (bob c) : ℝ) := by
    simp_rw [per]; simp [cellScore,witness,at_eval,block]
  rw [separator,LinearMap.sub_apply,LinearMap.sum_apply]
  simp only [LinearMap.sub_apply,LinearMap.sum_apply,hc]
  have raw := raw_violation n a
  have cast : (∑ c : Cell n a, (cellScore c (bob c) : ℝ)) = 6/5 := by rw [← Rat.cast_sum,raw]; norm_num
  rw [cast]; norm_num [at_eval,witness,block,tr_one]

theorem coordinate_cutoff (n a : Nat) : ∃ p ∈ flags (I:=X n) (Y:=Cell n a) (code a),
    p ∉ Coordinates.Local ∧ ∀ d : Cell n a, drop d p ∈ Coordinates.Local := by
  apply cutoff_of_rank saturator _ (convex_convexHull ..) (fun x => flags_vertex _ _ _)
    (witness n a) _ _ (separator n a) bound tight (violation n a) cylinder_rank
  · exact subset_convexHull ℝ _ ⟨alice,bob,measurement,bob_effect,rfl⟩
  · norm_num [witness,block,tr_one]

end
end BellCutoff.ManyAlice
