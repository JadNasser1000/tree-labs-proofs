import Source
import R3.Index
open Finset
open R3.Magic R3.Magic.Certificate
namespace Q6
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
abbrev Cnt := Sparse.Counts
abbrev code := Sparse.code

theorem plus (m n : Cnt) : code (m+n) = code m + code n := by
  simp only [code,Sparse.code,Pi.add_apply]
  omega

theorem inc (m : Cnt) (x : QP) : code (Sparse.incr m x) = weight x + code m := by
  have e : Sparse.incr m x = Sparse.incr 0 x + m := by
    funext y
    simp [Sparse.incr]
  rw [e,plus]
  have h : ∀ z : QP, code (Sparse.incr 0 z) = weight z := by decide +kernel
  rw [h]

theorem encoded {n : ℕ} (w : Word n) : code (R3.Magic.Certificate.multiplicity w) = enc w := by
  induction n with
  | zero => rw [Sparse.mult_zero]; rfl
  | succ n ih => rw [Sparse.mult_succ,inc,ih]; rfl

theorem digit {a b c d : ℕ} (ha : a ≤ 10) (hc : c ≤ 10)
    (e : a + 11*b = c + 11*d) : a = c ∧ b = d := by omega

def lin (m : Cnt) : ℕ :=
  m (0,0) + 11*(m (0,1) + 11*(m (0,2) + 11*(m (1,0) + 11*(m (1,1) +
    11*(m (1,2) + 11*(m (2,0) + 11*(m (2,1) + 11*m (2,2))))))))

theorem lin_eq (m : Cnt) : code m = lin m := by
  unfold code Sparse.code lin
  ring

theorem separate {u v : Word 10} (h : enc u = enc v) : R3.Magic.Certificate.multiplicity u = R3.Magic.Certificate.multiplicity v := by
  have bound (w : Word 10) (x : QP) : R3.Magic.Certificate.multiplicity w x ≤ 10 := by
    simpa using (card_le_univ (univ.filter fun i => w i = x))
  rw [← encoded,← encoded,lin_eq,lin_eq] at h
  unfold lin at h
  obtain ⟨h0,h⟩ := digit (bound _ _) (bound _ _) h
  obtain ⟨h1,h⟩ := digit (bound _ _) (bound _ _) h
  obtain ⟨h2,h⟩ := digit (bound _ _) (bound _ _) h
  obtain ⟨h3,h⟩ := digit (bound _ _) (bound _ _) h
  obtain ⟨h4,h⟩ := digit (bound _ _) (bound _ _) h
  obtain ⟨h5,h⟩ := digit (bound _ _) (bound _ _) h
  obtain ⟨h6,h⟩ := digit (bound _ _) (bound _ _) h
  obtain ⟨h7,h8⟩ := digit (bound _ _) (bound _ _) h
  funext x
  have all : ∀ a : F, a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel
  rcases x with ⟨a,b⟩
  rcases all a with rfl|rfl|rfl <;> rcases all b with rfl|rfl|rfl <;> assumption

def routes (s : ByteArray) (d : Table) : Routes 10328 where
  left := left s
  right := right s
  tag m n := tag d (code m) (code n)
  move m n := image (perm (raw d (code m) (code n)))

theorem symmTag (s : ByteArray) (d : Table) (m n : Cnt) :
    (routes s d).tag m n = (routes s d).tag n m := by
  simp only [routes,tag,raw,key]
  rw [min_comm (code m), max_comm (code m)]
  by_cases h : color (code m) = color (code n)
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

def codeList (n : ℕ) := (R4.counts Degree.points n).map fun p => (code p.1,p.2)
def quadList := Degree.points.flatMap fun x =>
  Degree.points.flatMap fun y =>
  Degree.points.flatMap fun u =>
  Degree.points.map fun v =>
    let q := (x,y,u,v)
    (code (R3.Magic.Certificate.multiplicity (quartetWord q)),code (R3.Magic.Certificate.multiplicity (quartetWord (shifted4 q))))
def classes := (R4.counts Degree.points 10).all fun p =>
  color (code p.1) == R4.label p.1
end Q6
