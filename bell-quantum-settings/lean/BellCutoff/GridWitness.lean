module
public import BellCutoff.GridRank
public import BellCutoff.Realize
@[expose] public section
namespace BellCutoff.TwoAlice
open Coordinates Realize
open Five (Mat Projector born)
noncomputable section
abbrev L (a : Nat) := NonzeroLabel a
abbrev ESpace (a : Nat) := Space Bool (L a) (Setting a)
abbrev code (a : Nat) := Equiv.refl (Option (L a))

def measurementAt {a : Nat} (i : Bool) (z : Option (L a)) : Mat :=
  let P := if i then c else r
  match z with
  | none => 1-P
  | some v => if v=0 then P else 0

theorem measurement (a : Nat) (i : Bool) : Outcomes.Measurement (measurementAt (a:=a) i) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|v)
    · cases i <;> simp only [measurementAt,↓reduceIte] <;> decide +kernel
    · cases i <;> by_cases h : v=0 <;> simp only [measurementAt,h,↓reduceIte] <;> decide +kernel
  · rw [Fintype.sum_option]; simp [measurementAt]
  · rintro (_|v) (_|w) h
    · contradiction
    · cases i <;> by_cases k : w=0 <;> simp only [measurementAt,k,↓reduceIte] <;> decide +kernel
    · cases i <;> by_cases k : v=0 <;> simp only [measurementAt,k,↓reduceIte] <;> decide +kernel
    · by_cases k : v=0 <;> by_cases j : w=0 <;> simp_all [measurementAt]

def active {a : Nat} (y : Option (Setting a)) (i : Bool) : ESpace a →ₗ[ℝ] ℝ :=
  atCoord y none - entry y i none

def coeff {a : Nat} (y : Setting a) : ESpace a →ₗ[ℝ] ℝ := match y with
  | none => active (some none) false + active (some none) true - atCoord (some none) none
  | some (i,j) => entry (some y) true (some j) - entry (some y) false (some i)

def separator (a : Nat) : ESpace a →ₗ[ℝ] ℝ :=
  atCoord none none + (a:ℝ) • active none false - active none true + ∑ y, coeff y

theorem active_det {a : Nat} (s : Grid.StringOf (L a)) (b : Setting a → Bool)
    (y : Option (Setting a)) (i : Bool) :
    active y i (vertex s b) = Coordinates.bob b y * Grid.indicator (s i ≠ none) := by
  by_cases h : s i=none <;> simp [active,entry_vertex,at_eval,Coordinates.vertex,alice,Grid.indicator,h]

def baseline {a : Nat} (s : Grid.StringOf (L a)) : ℝ :=
  1 + a*Grid.indicator (s false ≠ none) - Grid.indicator (s true ≠ none)

theorem on_vertex {a : Nat} (s : Grid.StringOf (L a)) (b : Setting a → Bool) :
    separator a (vertex s b) = baseline s + ∑ y, if b y then Grid.ell y s else 0 := by
  have ev (y : Setting a) : coeff y (vertex s b) = if b y then Grid.ell y s else 0 := by
    rcases y with _|⟨i,j⟩ <;> split <;>
      simp_all [coeff,Grid.ell,Grid.indicator,at_eval,active_det,entry_vertex,Coordinates.bob,Coordinates.vertex,Coordinates.alice]
  simp [separator,LinearMap.sum_apply,ev,baseline,at_eval,active_det,Coordinates.vertex,Coordinates.bob,Coordinates.alice]

theorem min_sum {a : Nat} (s : Grid.StringOf (L a)) :
    baseline s + ∑ y : Setting a, min (Grid.ell y s) 0 = 0 := by
  classical
  simp only [Setting,Fintype.sum_option,Fintype.sum_prod_type,Grid.minimum]
  cases h : s false with
  | none => cases k : s true <;> simp [baseline,h,k,Grid.starMinimum,Grid.pairMinimum,Grid.indicator]
  | some i => cases k : s true with
    | none => simp [baseline,h,k,Grid.starMinimum,Grid.pairMinimum,Grid.indicator,L,NonzeroLabel,Finset.sum_ite_irrel]; ring
    | some j =>
      have card : (Finset.univ.filter (fun x : L a => ¬ j=x)).card = a := by
        have eq : Finset.univ.filter (fun x : L a => ¬ j=x) = Finset.univ.erase j := by
          ext x; simp [eq_comm]
        simp [eq,L,NonzeroLabel]
      simp [baseline,h,k,Grid.starMinimum,Grid.pairMinimum,Grid.indicator,
        ite_and,Finset.sum_ite_irrel,Finset.sum_ite,card]

theorem bound {a : Nat} (s : Grid.StringOf (L a)) (b : Setting a → Bool) :
    0 ≤ separator a (vertex s b) := by
  rw [on_vertex]
  apply (min_sum s).ge.trans
  apply add_le_add_right
  apply Finset.sum_le_sum; intro y _; cases b y <;> simp

theorem tight {a : Nat} (u : Grid.StringOf (L a) × Option (Setting a)) :
    separator a (vertex (Grid.saturator u).1 (Grid.saturator u).2) = 0 := by
  rcases u with ⟨s,j⟩
  change separator a (vertex s (Grid.reply s j)) = 0
  rw [on_vertex]
  apply Eq.trans _ (min_sum s)
  congr 1; apply Finset.sum_congr rfl; intro y _
  have best : (if Saturation.best Grid.ell s y then Grid.ell y s else 0) = min (Grid.ell y s) 0 := by
    by_cases h : Grid.ell y s < 0 <;> simp [Saturation.best,h,min_def] <;> grind
  rw [← best]
  cases j with
  | none => rfl
  | some c => by_cases h : Grid.ell c s=0 <;> by_cases e : y=c <;>
      simp [Grid.reply,h,e,Function.update_of_ne]

def witness (a : Nat) : ESpace a := block (code a) measurementAt bob

theorem violation (a : Nat) : separator a (witness a) < 0 := by
  have act (y : Option (Setting a)) (i : Bool) : active y i (witness a) =
      (born (if i then c else r) (y.elim 1 bob) : ℝ) := by
    rw [active,LinearMap.sub_apply]
    have e := entry_block (code a) measurementAt bob (measurement a) y i none
    simp only [code,Equiv.refl_apply] at e
    unfold witness
    rw [e,at_eval]
    simp [block,measurementAt,born_sub_left]
  have st : coeff (a:=a) none (witness a) = (born (r+c-1) (bob (a:=a) none) : ℝ) := by
    simp only [coeff,LinearMap.sub_apply,LinearMap.add_apply,act]
    simp [witness,at_eval,block,born,Matrix.transpose_add,Matrix.transpose_sub,add_mul,sub_mul]; ring
  have pr (i j : L a) : coeff (some (i,j)) (witness a) = (term i j : ℝ) := by
    simp only [coeff,LinearMap.sub_apply]
    change (block (code a) measurementAt bob (some (some (i,j)),some (true,j)) -
      block (code a) measurementAt bob (some (some (i,j)),some (false,i))) = _
    simp [block,code,measurementAt,term,row,col,born_sub_left]
  have hraw := raw_violation a
  unfold score at hraw
  simp only [separator,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,Setting,Fintype.sum_option,Fintype.sum_prod_type,st,pr,act,smul_eq_mul]
  have hn : atCoord (I:=Bool) (A:=L a) (Y:=Setting a) none none (witness a) = 1 := by
    norm_num [witness,at_eval,block,tr_one]
  rw [hn]; push_cast; exact_mod_cast (by linarith only [hraw] :
    1+(a:ℚ)*born r 1-born c 1+(born (r+c-1) (bob (a:=a) none)+∑ i,∑ j,term (a:=a) i j)<0)

theorem coordinate_cutoff (a : Nat) : ∃ p ∈ flags (I:=Bool) (Y:=Setting a) (code a),
    p ∉ Coordinates.Local ∧ ∀ d : Setting a, drop d p ∈ Coordinates.Local := by
  apply cutoff_of_rank Grid.saturator _ (convex_convexHull ..) (fun x => flags_vertex _ _ _)
    (witness a) _ _ (separator a) bound tight (violation a) Grid.grid_rank
  · exact subset_convexHull ℝ _ ⟨measurementAt,bob,measurement a,(projective a).2,rfl⟩
  · norm_num [witness,block,tr_one]

end
end BellCutoff.TwoAlice
