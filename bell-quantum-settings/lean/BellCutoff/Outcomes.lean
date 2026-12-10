module
public import BellCutoff.Qubit
public import BellCutoff.Scenario

/-! Relabeling and padding the Bob outputs of a full conditional probability
table. A quantum block uses a rational real-projective measurement on each
half of the two-qubit Bell state. Arbitrary finite convex mixtures are allowed. -/
@[expose] public section
namespace BellCutoff.Outcomes
open Set Five
noncomputable section
variable {I Y A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E]
abbrev Table (I Y A B : Type*) := I → Y → A → B → ℝ

def deterministic (s : I → A) (t : Y → B) : Table I Y A B :=
  fun i y a b => if s i = a ∧ t y = b then 1 else 0

def Local : Set (Table I Y A B) :=
  convexHull ℝ (range fun st : (I → A) × (Y → B) => deterministic st.1 st.2)

def Measurement {D : Type*} [Fintype D] (m : D → Mat) : Prop :=
  (∀ d, Projector (m d)) ∧ (∑ d, m d) = 1 ∧ ∀ d e, d ≠ e → m d * m e = 0

def Quantum : Set (Table I Y A B) := convexHull ℝ
  {p | ∃ (a : I → A → Mat) (b : Y → B → Mat),
    (∀ i, Measurement (a i)) ∧ (∀ y, Measurement (b y)) ∧
    ∀ i y u v, p i y u v = (born (a i u) (b y v) : ℝ)}

def pad : Table I Y A B →ₗ[ℝ] Table I Y A (B ⊕ E) where
  toFun p i y a := Sum.elim (p i y a) (fun _ => 0)
  map_add' p q := by funext i y a v; cases v <;> simp
  map_smul' c p := by funext i y a v; cases v <;> simp

def collapse (b₀ : B) : Table I Y A (B ⊕ E) →ₗ[ℝ] Table I Y A B where
  toFun p i y a b := p i y a (.inl b) + if b=b₀ then ∑ e, p i y a (.inr e) else 0
  map_add' p q := by
    funext i y a b
    by_cases h : b=b₀ <;> simp [h,Finset.sum_add_distrib]; ring
  map_smul' c p := by
    funext i y a b
    by_cases h : b=b₀ <;> simp [h,Finset.mul_sum,mul_add]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq E] in
theorem collapse_pad (b₀ : B) (p : Table I Y A B) :
    collapse (E:=E) b₀ (pad p) = p := by
  funext i y a b; simp [collapse,pad]

private theorem hull_map {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (f : U →ₗ[ℝ] V) (S : Set U) (T : Set V)
    (hT : Convex ℝ T) (h : ∀ z ∈ S, f z ∈ T) {x : U} (hx : x ∈ convexHull ℝ S) : f x ∈ T :=
  (convexHull_min (t := f ⁻¹' T) (fun _ hz => h _ hz) (hT.linear_preimage f)) hx

omit [Fintype A] [Fintype B] [Fintype E] in
theorem pad_local {p : Table I Y A B} (hp : p ∈ Local) : pad (E:=E) p ∈ Local := by
  apply hull_map _ _ _ (convex_convexHull ..) _ hp
  rintro _ ⟨⟨s,t⟩,rfl⟩
  apply subset_convexHull
  refine ⟨(s,fun y => Sum.inl (t y)),?_⟩
  funext i y a b; cases b <;> simp [deterministic,pad]

omit [Fintype A] [Fintype B] in
theorem collapse_local (b₀ : B) {p : Table I Y A (B ⊕ E)} (hp : p ∈ Local) :
    collapse b₀ p ∈ Local := by
  apply hull_map _ _ _ (convex_convexHull ..) _ hp
  rintro _ ⟨⟨s,t⟩,rfl⟩
  apply subset_convexHull
  refine ⟨(s,fun y => (t y).elim id (fun _ => b₀)),?_⟩
  funext i y a b
  cases h : t y with
  | inl v => simp [deterministic,collapse,h]
  | inr e =>
    by_cases ha : s i=a <;> simp [deterministic,collapse,h,ha,eq_comm]

omit [DecidableEq B] [DecidableEq E] in
private theorem pad_measurement (m : B → Mat) (hm : Measurement m) :
    Measurement (Sum.elim m (fun _ : E => 0)) := by
  refine ⟨?_,?_,?_⟩
  · rintro (b|e)
    · exact hm.1 b
    · exact (by decide +kernel : Projector (0:Mat))
  · simpa [Fintype.sum_sum_type] using hm.2.1
  · rintro (b|e) (c|f) h <;> simp_all [hm.2.2]

omit [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem pad_quantum {p : Table I Y A B} (hp : p ∈ Quantum) : pad (E:=E) p ∈ Quantum := by
  apply hull_map _ _ _ (convex_convexHull ..) _ hp
  rintro q ⟨a,b,ha,hb,eq⟩
  apply subset_convexHull
  refine ⟨a,fun y => Sum.elim (b y) (fun _ => 0),ha,fun y => pad_measurement _ (hb y),?_⟩
  rintro i y u (v|e)
  · exact eq i y u v
  · simp [pad,born]

def restrict {d : Y} (p : Table I Y A B) : Table I {y : Y // y ≠ d} A B :=
  fun i y => p i y.val

/-- Adding any finite number of Bob outcomes preserves the quantum witness,
nonlocality against arbitrary real convex mixtures, and locality of every
one-setting deletion. -/
theorem cutoff_padding (b₀ : B) (p : Table I Y A B) (hq : p ∈ Quantum)
    (hn : p ∉ Local) (hd : ∀ d, restrict (d:=d) p ∈ Local) :
    pad (E:=E) p ∈ Quantum ∧ pad (E:=E) p ∉ Local ∧
      ∀ d, restrict (d:=d) (pad (E:=E) p) ∈ Local := by
  refine ⟨pad_quantum hq, fun h => hn ?_, fun d => pad_local (E:=E) (hd d)⟩
  simpa [collapse_pad] using collapse_local b₀ h

end
end BellCutoff.Outcomes
