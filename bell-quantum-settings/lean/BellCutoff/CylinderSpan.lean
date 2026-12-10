module
public import BellCutoff.CylinderRank
public import BellCutoff.Response
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace BellCutoff.Partition
open Coordinates Saturation
noncomputable section
variable {n a : Nat}
local instance : DecidableEq (Cell n a) := Classical.decEq _

abbrev Label (a : Nat) := Fin (a+1)

def encoded (s : StringOf n a) (i : X n) : Option (Label a) := finSuccEquiv (a+1) (s i)

def reply (s : StringOf n a) (j : Option (Cell n a)) : Cell n a → Bool := match j with
  | none => best ell s
  | some y => if ell y s = 0 then Function.update (best ell s) y true else best ell s

def saturator (u : StringOf n a × Option (Cell n a)) : Replies (X n) (Label a) (Cell n a) :=
  (encoded u.1,reply u.1 u.2)

/-- Unconditional deletion certificate on the entire homogeneous behavior
space for the cylinder facet, for every X ≥ 3 and A ≥ 2. -/
theorem cylinder_rank (d : Cell n a) (G : Space (X n) (Label a) (Retain d) →ₗ[ℝ] ℝ)
    (vanish : ∀ u, G (drop d (vertex (saturator u).1 (saturator u).2)) = 0)
    (s : X n → Option (Label a)) (b : Retain d → Bool) : G (vertex s b) = 0 := by
  let F := G.comp (drop d)
  let g (t : StringOf n a) := row F none (encoded t)
  let h (c : Cell n a) (t : StringOf n a) := row F (some c) (encoded t)
  have ev (t : StringOf n a) (r : Cell n a → Bool) :
      F (vertex (encoded t) r) = eval g h t r := evaluated F _ _
  have atBest (t : StringOf n a) : eval g h t (best ell t) = 0 :=
    (ev t _).symm.trans (vanish (t,none))
  have hs (t : StringOf n a) (c : Cell n a) (he : ell c t = 0) :
      eval g h t (Function.update (best ell t) c true) = 0 := by
    rw [← ev]
    simpa only [saturator,reply,he,ite_true,F,LinearMap.comp_apply] using vanish (t,some c)
  have hh := cylinder_deletion d (weight F (none,none))
    (fun i u => response F none i (finSuccEquiv (a+1) u))
    (fun c => weight F (some c,none))
    (fun c i u => response F (some c) i (finSuccEquiv (a+1) u)) g h
    (fun _ => rfl) (fun _ _ => rfl) atBest hs (fun t => missing_row d G (encoded t))
  let t (i : X n) : A a := (finSuccEquiv (a+1)).symm (s i)
  have he : encoded t = s := funext fun i => (finSuccEquiv (a+1)).apply_symm_apply (s i)
  rw [← he,← extend_drop d b (encoded t)]
  change F (vertex (encoded t) _) = 0
  rw [ev]
  simp [eval,hh.1,hh.2]

end
end BellCutoff.Partition
