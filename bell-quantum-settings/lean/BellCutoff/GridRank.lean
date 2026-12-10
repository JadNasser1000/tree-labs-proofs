module
public import BellCutoff.Grid
public import BellCutoff.Response
@[expose] public section
namespace BellCutoff.Grid
open Coordinates Saturation
noncomputable section
variable {L : Type*} [Fintype L] [DecidableEq L]
abbrev Setting (L : Type*) := Option (L × L)
abbrev StringOf (L : Type*) := Bool → Option L

def ell : Setting L → StringOf L → ℝ
  | none,s => indicator (s false ≠ none) + indicator (s true ≠ none) - 1
  | some (i,j),s => indicator (s true=some j) - indicator (s false=some i)

def pair (a b : Option L) (i : Bool) := if i then b else a

def reply (s : StringOf L) (j : Option (Setting L)) : Setting L → Bool := match j with
  | none => best ell s
  | some y => if ell y s = 0 then Function.update (best ell s) y true else best ell s

def saturator (u : StringOf L × Option (Setting L)) : Replies Bool L (Setting L) :=
  (u.1,reply u.1 u.2)

omit [Fintype L] in
theorem minimum (y : Setting L) (s : StringOf L) : min (ell y s) 0 =
    match y with
    | none => starMinimum (s false) (s true)
    | some (i,j) => pairMinimum i j (s false) (s true) := by
  rcases y with _|⟨i,j⟩
  · by_cases h : s false=none <;> by_cases k : s true=none <;>
      simp [ell,indicator,starMinimum,h,k]
  · by_cases h : s false=some i <;> by_cases k : s true=some j <;>
      simp [ell,indicator,pairMinimum,h,k]

theorem grid_rank (d : Setting L) (G : Space Bool L (Retain d) →ₗ[ℝ] ℝ)
    (vanish : ∀ u, G (drop d (vertex (saturator u).1 (saturator u).2)) = 0)
    (s : StringOf L) (b : Retain d → Bool) : G (vertex s b) = 0 := by
  classical
  let F := G.comp (drop d)
  let g := row F none
  let h (c : Setting L) := row F (some c)
  let u (y : Option (Setting L)) (a : Option L) :=
    weight F (y,none) + response F y false a
  let v (y : Option (Setting L)) (b : Option L) := response F y true b
  have eq (y) (t : StringOf L) : row F y t = u y (t false) + v y (t true) := by
    simp [row,u,v,additiveValue]; ring
  have bestVal (t : StringOf L) : eval g h t (best ell t) = 0 :=
    (evaluated F _ _).symm.trans (vanish (t,none))
  have switchVal (t : StringOf L) (c : Setting L) (he : ell c t = 0) :
      eval g h t (Function.update (best ell t) c true) = 0 := by
    rw [← evaluated F]
    simpa only [saturator,reply,he,ite_true,F,LinearMap.comp_apply] using vanish (t,some c)
  have hh : (∀ t, g t = 0) ∧ ∀ c t, h c t = 0 := by
    apply deletion_annihilator ell h g d bestVal switchVal (fun t => missing_row d G t)
    · rcases d with _|⟨i,j⟩
      · exact ⟨pair none none,by simp [ell,pair,indicator]⟩
      · exact ⟨pair (some i) none,by simp [ell,pair,indicator]⟩
    · intro y ht
      have ht' (a b : Option L) (he : ell y (pair a b) = 0) :
          u (some y) a + v (some y) b = 0 := by
        simpa [h,eq,pair] using ht (pair a b) he
      cases y with
      | none =>
        let U := u (some none)
        let V := v (some none)
        have left (i : L) := ht' (some i) none (by simp [ell,pair,indicator])
        have right (j : L) := ht' none (some j) (by simp [ell,pair,indicator])
        refine ⟨-(U none+V none),fun t => ?_⟩
        have e := star_ties U V left right (t false) (t true)
        change row F _ t = _
        rw [eq]; unfold ell; dsimp [U,V] at e ⊢; linarith only [e]
      | some ij =>
        obtain ⟨i,j⟩ := ij
        let U := u (some (some (i,j)))
        let V := v (some (some (i,j)))
        have rectangle (a b : Option L) (ha : a ≠ some i) (hb : b ≠ some j) :=
          ht' a b (by simp [ell,pair,indicator,ha,hb])
        have corner := ht' (some i) (some j) (by simp [ell,pair,indicator])
        refine ⟨-(U (some i)-U none),fun t => ?_⟩
        have e := pair_ties i j U V rectangle corner (t false) (t true)
        change row F _ t = _
        rw [eq]; unfold ell; dsimp [U,V] at e ⊢; linarith only [e]
    · intro c hc
      have grid (a b : Option L) : -(u none a) + -(v none b) =
          c none * starMinimum a b + ∑ k, ∑ l, c (some (k,l)) * pairMinimum k l a b := by
        have e := hc (pair a b)
        simp only [g,eq,minimum,Fintype.sum_option,Fintype.sum_prod_type,pair,
          Bool.false_eq_true,↓reduceIte] at e
        linarith
      have all (y : Setting L) : c y = c none := by
        cases y with
        | none => rfl
        | some ij => exact multipliers_equal _ _ _ _ grid ij.1 ij.2
      exact fun y z => (all y).trans (all z).symm
  rw [← extend_drop d b s]
  change F (vertex s _) = 0
  rw [evaluated]
  change eval g h _ _ = 0
  simp [eval,hh.1,hh.2]

end
end BellCutoff.Grid
