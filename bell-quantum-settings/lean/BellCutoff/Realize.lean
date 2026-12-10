module
public import BellCutoff.Outcomes
public import BellCutoff.Response
@[expose] public section
namespace BellCutoff.Realize
open Coordinates Outcomes Set
open Five (Mat Projector born)
noncomputable section
variable {I A Y D : Type*} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]

def atCoord (y : Option Y) (x : Axis I A) : Space I A Y →ₗ[ℝ] ℝ := LinearMap.proj (y,x)

/-- Alice's full outcome at fixed Bob row; none is reconstructed by normalization. -/
def entry (y : Option Y) (i : I) : Option A → (Space I A Y →ₗ[ℝ] ℝ)
  | some a => atCoord y (some (i,a))
  | none => atCoord y none - ∑ a : A, atCoord y (some (i,a))

def full (e : D ≃ Option A) : Space I A Y →ₗ[ℝ] Table I Y D Bool where
  toFun p i y a b := if b then entry (some y) i (e a) p
    else entry none i (e a) p - entry (some y) i (e a) p
  map_add' p q := by funext i y a b; cases b <;> simp [sub_add_sub_comm]
  map_smul' c p := by funext i y a b; cases b <;> simp [mul_sub]

omit [Fintype A] [DecidableEq A] in
theorem at_eval (y : Option Y) (x : Axis I A) (p : Space I A Y) : atCoord y x p = p (y,x) := rfl

omit [DecidableEq D] in
theorem entry_vertex (y : Option Y) (i : I) (a : Option A) (s : I → Option A) (b : Y → Bool) :
    entry y i a (vertex s b) = bob b y * (if s i=a then 1 else 0) := by
  cases a with
  | some a => rfl
  | none => cases h : s i with
    | none => simp [entry,at_eval,vertex,alice,h,LinearMap.sum_apply]
    | some a => simp [entry,at_eval,vertex,alice,h,LinearMap.sum_apply,mul_ite]

omit [Fintype D] in
theorem full_vertex (e : D ≃ Option A) (s : I → Option A) (b : Y → Bool) :
    full e (vertex s b) = deterministic (fun i => e.symm (s i)) b := by
  funext i y a j
  have eq : e.symm (s i) = a ↔ s i=e a := e.symm_apply_eq
  cases j <;> cases h : b y <;> by_cases same : s i=e a <;>
    simp [full,deterministic,entry_vertex,Coordinates.bob,h,eq,same]

def block (e : D ≃ Option A) (m : I → D → Mat) (r : Y → Mat) : Space I A Y :=
  fun k => (born (match k.2 with | none => 1 | some (i,a) => m i (e.symm (some a)))
    (k.1.elim 1 r) : ℝ)

def binary (r : Mat) (b : Bool) := if b then r else 1-r

theorem binary_measurement (r : Mat) (hr : Projector r) : Measurement (binary r) := by
  obtain ⟨ht,hi⟩ := hr
  refine ⟨?_,?_,?_⟩
  · rintro (_|_) <;> simp [binary,Projector,ht,hi,Matrix.transpose_sub,sub_mul,mul_sub]
  · simp [binary]
  · rintro (_|_) (_|_) h <;> simp_all [binary,sub_mul,mul_sub]

theorem born_sub_left (x y z : Mat) : born (x-y) z = born x z - born y z := by
  simp [born,Matrix.transpose_sub,sub_mul]; ring
theorem born_sub_right (x y z : Mat) : born x (y-z) = born x y - born x z := by
  simp [born,mul_sub]; ring

def bornLeft (b : Mat) : Mat →ₗ[ℚ] ℚ where
  toFun a := born a b
  map_add' x y := by simp [born,Matrix.transpose_add,add_mul]; ring
  map_smul' c x := by simp [born, Matrix.trace_smul]; ring

omit [DecidableEq A] [DecidableEq D] in
theorem entry_block (e : D ≃ Option A) (m : I → D → Mat) (r : Y → Mat)
    (hm : ∀ i, Measurement (m i)) (y : Option Y) (i : I) (a : D) :
    entry y i (e a) (block e m r) = (born (m i a) (y.elim 1 r) : ℝ) := by
  cases ha : e a with
  | some b => simp [entry,at_eval,block,← ha]
  | none =>
    have sum : m i a + ∑ b : A, m i (e.symm (some b)) = 1 := by
      have eq := (e.symm.sum_comp (m i)).trans (hm i).2.1
      rw [Fintype.sum_option,← ha,e.symm_apply_apply] at eq
      exact eq
    have eq := congrArg (bornLeft (y.elim 1 r)) sum
    simp only [map_add,map_sum] at eq
    change born (m i a) _ + ∑ b : A, born (m i (e.symm (some b))) _ = born 1 _ at eq
    simp only [entry,LinearMap.sub_apply,LinearMap.sum_apply,at_eval,block]
    exact_mod_cast (by linarith only [eq] : born 1 (y.elim 1 r) -
        ∑ b : A, born (m i (e.symm (some b))) (y.elim 1 r) = born (m i a) (y.elim 1 r))

def flags (e : D ≃ Option A) : Set (Space I A Y) := convexHull ℝ
  {q | ∃ m r, (∀ i, Measurement (m i)) ∧ (∀ y, Projector (r y)) ∧ q = block e m r}

theorem tr_one : born 1 1 = 1 := by decide +kernel

def detM (v : D) (a : D) : Mat := if v=a then 1 else 0

theorem det_measurement (v : D) : Measurement (detM v) := by
  classical
  refine ⟨fun d => ?_,?_,?_⟩
  · by_cases h : v=d <;> simp only [detM,h,↓reduceIte] <;> decide +kernel
  · simp [detM]
  · intro d f h; by_cases hd : v=d <;> by_cases hf : v=f <;> simp_all [detM]

omit [Fintype A] in
theorem flags_vertex (e : D ≃ Option A) (s : I → Option A) (b : Y → Bool) :
    vertex s b ∈ flags e := by
  apply subset_convexHull
  refine ⟨fun i => detM (e.symm (s i)),fun y => if b y then 1 else 0,
    fun i => det_measurement _,fun y => ?_,?_⟩
  · dsimp; cases b y <;> decide +kernel
  · funext k
    obtain ⟨y,x⟩ := k
    rcases y with _|y <;> rcases x with _|⟨i,a⟩ <;>
      simp [block,vertex,alice,Coordinates.bob,detM,tr_one] <;>
      split_ifs <;> simp_all [born,Matrix.trace]

omit [DecidableEq A] [DecidableEq D] in
theorem full_quantum (e : D ≃ Option A) {p : Space I A Y} (hp : p ∈ flags e) :
    full e p ∈ Outcomes.Quantum := by
  have incl : flags (I:=I) (Y:=Y) e ⊆ (full e) ⁻¹' Outcomes.Quantum := by
    apply convexHull_min _ ((convex_convexHull ..).linear_preimage _)
    rintro _ ⟨m,r,hm,hr,rfl⟩
    apply subset_convexHull
    refine ⟨m,fun y => binary (r y),hm,fun y => binary_measurement _ (hr y),?_⟩
    rintro i y a (_|_) <;> simp [full,entry_block e m r hm,binary,born_sub_right]
  exact incl hp

end
end BellCutoff.Realize
