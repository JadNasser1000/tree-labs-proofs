module
public import Moore.Planes
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Moore
abbrev Site := Block × Layer

/-- Point p is incident with line l precisely at one of the tabulated offsets. -/
def Inc (r : Incidence) (p l : Site) : Prop := l.2 - p.2 ∈ r p.1 l.1
instance (r : Incidence) (p l : Site) : Decidable (Inc r p l) := inferInstanceAs (Decidable (_ ∈ _))

def rows (r : Incidence) (i : Block) : Finset Site :=
  (Finset.univ : Finset Block).biUnion fun j => (r i j).toFinset.image (fun d => (j,d))
def columns (r : Incidence) (j : Block) : Finset Site :=
  (Finset.univ : Finset Block).biUnion fun i => (r i j).toFinset.image (fun d => (i,-d))

@[simp] theorem in_rows (r : Incidence) (i : Block) (l : Site) :
    l ∈ rows r i ↔ Inc r (i,0) l := by
  obtain ⟨j,d⟩ := l
  simp [rows, Inc]

@[simp] theorem in_columns (r : Incidence) (j : Block) (p : Site) :
    p ∈ columns r j ↔ Inc r p (j,0) := by
  obtain ⟨i,d⟩ := p
  simp [columns, Inc]

/-- The full neighborhoods at arbitrary layers are translates of these two lists. -/
def translate (t : Layer) : Site ≃ Site where
  toFun p := (p.1,p.2+t)
  invFun p := (p.1,p.2-t)
  left_inv _ := by simp
  right_inv _ := by simp

theorem inc_translate (r : Incidence) (t : Layer) (p l : Site) :
    Inc r (translate t p) (translate t l) ↔ Inc r p l := by simp [Inc, translate]

def common (r : Incidence) (i k : Block) (d : Layer) :=
  (rows r i).filter (fun l => Inc r (k,d) l)

def NoSquare (r : Incidence) : Prop :=
  ∀ p q l m, Inc r p l → Inc r q l → Inc r p m → Inc r q m → p ≠ q → l = m

theorem noSquare_of_counts (r : Incidence)
    (h : ∀ i k d, (i,0) ≠ ((k,d) : Site) → (common r i k d).card ≤ 1) : NoSquare r := by
  intro p q l m hpl hql hpm hqm hpq
  let t := -p.2
  have hne : (p.1,0) ≠ ((q.1,q.2+t) : Site) := by
    intro he
    apply hpq
    apply (translate t).injective
    simpa [translate, t] using he
  have mem (v : Site) (a : Inc r p v) (b : Inc r q v) :
      translate t v ∈ common r p.1 q.1 (q.2+t) := by
    rw [common, Finset.mem_filter, in_rows]
    constructor
    · simpa [translate, t] using (inc_translate r t p v).mpr a
    · exact (inc_translate r t q v).mpr b
  exact (translate t).injective ((Finset.card_le_one.mp (h _ _ _ hne)) _ (mem _ hpl hql) _ (mem _ hpm hqm))

/-- A simple six-cycle consists of three distinct points and three distinct
lines, alternating in cyclic order. A square is precisely the configuration
excluded by NoSquare. All cycles in a bipartite graph alternate. -/
def Hexagon (r : Incidence) (a b c l m n : Site) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ l ≠ m ∧ m ≠ n ∧ n ≠ l ∧
  Inc r a l ∧ Inc r b l ∧ Inc r b m ∧ Inc r c m ∧ Inc r c n ∧ Inc r a n

/-- A bipartite simple graph of girth six attaining the degree-ten Moore bound. -/
structure MooreTenSix (r : Incidence) : Prop where
  pointDegree : ∀ p : Site, Nat.card {l // Inc r p l} = 10
  lineDegree : ∀ l : Site, Nat.card {p // Inc r p l} = 10
  noSquare : NoSquare r
  sixCycle : ∃ a b c l m n, Hexagon r a b c l m n
  order : Nat.card (Sum Site Site) = 2*(1+9+9^2)

theorem pointDegree_of_rows (r : Incidence) (h : ∀ i, (rows r i).card = 10) (p : Site) :
    Nat.card {l // Inc r p l} = 10 := by
  let e : {l // l ∈ rows r p.1} ≃ {l // Inc r p l} :=
    (translate p.2).subtypeEquiv (fun l => by
      rw [in_rows, ← inc_translate r p.2 (p.1,0) l]
      simp [translate])
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, h]

theorem lineDegree_of_columns (r : Incidence) (h : ∀ j, (columns r j).card = 10) (l : Site) :
    Nat.card {p // Inc r p l} = 10 := by
  let e : {p // p ∈ columns r l.1} ≃ {p // Inc r p l} :=
    (translate l.2).subtypeEquiv (fun p => by
      rw [in_columns, ← inc_translate r l.2 p (l.1,0)]
      simp [translate])
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, h]

end Moore
