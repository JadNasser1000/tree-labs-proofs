module
public import Moore.Examples
public import Moore.Sets
@[expose] public section
namespace Moore

/-- The simple undirected incidence graph on all 182 vertices. -/
def Adj (r : Incidence) : Vertex → Vertex → Prop
  | .inl p,.inr l => Inc r p l
  | .inr l,.inl p => Inc r p l
  | _,_ => False

abbrev next (n : Nat) (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def HasCycle (r : Incidence) (n : Nat) : Prop :=
  3 ≤ n ∧ ∃ v : Fin n → Vertex, Function.Injective v ∧ ∀ i, Adj r (v i) (v (next n i))

def side : Vertex → Bool | .inl _ => false | .inr _ => true
theorem adjacent_changes_side {r : Incidence} {p q : Vertex} (h : Adj r p q) : side p ≠ side q := by
  cases p <;> cases q <;> simp_all [Adj, side]

theorem no3 (r : Incidence) : ¬ HasCycle r 3 := by
  rintro ⟨_,v,_,h⟩
  have h0 : side (v 0) ≠ side (v 1) := adjacent_changes_side (h 0)
  have h1 : side (v 1) ≠ side (v 2) := adjacent_changes_side (h 1)
  have h2 : side (v 2) ≠ side (v 0) := adjacent_changes_side (h 2)
  cases e0 : side (v 0) <;> cases e1 : side (v 1) <;> cases e2 : side (v 2) <;> simp_all

theorem no5 (r : Incidence) : ¬ HasCycle r 5 := by
  rintro ⟨_,v,_,h⟩
  have h0 : side (v 0) ≠ side (v 1) := adjacent_changes_side (h 0)
  have h1 : side (v 1) ≠ side (v 2) := adjacent_changes_side (h 1)
  have h2 : side (v 2) ≠ side (v 3) := adjacent_changes_side (h 2)
  have h3 : side (v 3) ≠ side (v 4) := adjacent_changes_side (h 3)
  have h4 : side (v 4) ≠ side (v 0) := adjacent_changes_side (h 4)
  cases e0 : side (v 0) <;> cases e1 : side (v 1) <;> cases e2 : side (v 2) <;> cases e3 : side (v 3) <;> cases e4 : side (v 4) <;> simp_all

theorem no4 {r : Incidence} (ns : NoSquare r) : ¬ HasCycle r 4 := by
  rintro ⟨_,v,hin,h⟩
  have h0 : Adj r (v 0) (v 1) := h 0
  have h1 : Adj r (v 1) (v 2) := h 1
  have h2 : Adj r (v 2) (v 3) := h 2
  have h3 : Adj r (v 3) (v 0) := h 3
  have h02 : v 0 ≠ v 2 := hin.ne (by decide)
  have h13 : v 1 ≠ v 3 := hin.ne (by decide)
  rcases e0 : v 0 with p0|p0 <;> rcases e1 : v 1 with p1|p1 <;> rcases e2 : v 2 with p2|p2 <;> rcases e3 : v 3 with p3|p3 <;> simp_all [Adj]
  · exact h13 (ns _ _ _ _ h0 h1 h3 h2 h02)
  · exact h02 (ns _ _ _ _ h0 h3 h1 h2 h13)

theorem shorter_impossible {r : Incidence} (ns : NoSquare r) (n : Nat) (hn : n < 6) : ¬ HasCycle r n := by
  by_cases h : n < 3
  · exact fun c => (Nat.not_le_of_lt h) c.1
  have hn' : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  obtain rfl|rfl|rfl := hn'
  · exact no3 _
  · exact no4 ns
  · exact no5 _

theorem hexagon_cycle {r : Incidence} {a b c l m n : Site} (h : Hexagon r a b c l m n) : HasCycle r 6 := by
  obtain ⟨hab,hbc,hca,hlm,hmn,hnl,hal,hbl,hbm,hcm,hcn,han⟩ := h
  let v : Fin 6 → Vertex := ![.inl a,.inr l,.inl b,.inr m,.inl c,.inr n]
  refine ⟨by decide, v, ?_, ?_⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [v]
  · intro i
    fin_cases i <;> first | exact hal | exact hbl | exact hbm | exact hcm | exact hcn | exact han

theorem girth_six {r : Incidence} (h : MooreTenSix r) : HasCycle r 6 ∧ ∀ n < 6, ¬ HasCycle r n := by
  obtain ⟨a,b,c,l,m,n,hx⟩ := h.sixCycle
  exact ⟨hexagon_cycle hx, shorter_impossible h.noSquare⟩
end Moore
