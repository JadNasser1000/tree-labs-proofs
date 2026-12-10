module

public import RingObstruction.Main

/-!
# He–Hubeny–Rota ray #207: no finite weighted tree

`row207` is line 207 of `n=6/rays.txt` in Max Rota's catalogue of SSA-compatible extreme rays of
the six-party subadditivity cone, pinned at commit `e973df6e0aa6d1c8e551b13f1998defdd24e2686`
(file SHA-256 `4e39168b0d21e1723e98ea3c9c4f08b4c90c573519b47db257baab5079833344`). The file lists
the 63 nonempty subsets of `ABCDEF` by size, and lexicographically within a size. Values on sets
containing the purifier `O` are fixed by purity, `S(I) = S(Iᶜ)`.
`../checks/row_matches_source.py` compares this table with the source file.

Placing the seven labels on a ring in the order `A, B, D, F, O, E, C` turns `S207` into the ring
profile of `no_tree_ring` (checked by kernel evaluation, `decide +kernel`), which gives
`no_tree_ray207`.
-/

@[expose] public section

namespace RingObs

/-- The six parties `A, …, F` and the purifier `O`. -/
inductive L7
  | A | B | C | D | E | F | O
  deriving DecidableEq, Repr

open L7

instance : Fintype L7 :=
  ⟨{A, B, C, D, E, F, O}, fun x => by cases x <;> decide⟩

/-- Line 207 of Rota's `n=6/rays.txt`, paired with the subsets it is listed against. -/
def row207 : List (Finset L7 × ℕ) := [
    ({A}, 1),
    ({B}, 1),
    ({C}, 1),
    ({D}, 1),
    ({E}, 1),
    ({F}, 1),
    ({A, B}, 2),
    ({A, C}, 2),
    ({A, D}, 2),
    ({A, E}, 2),
    ({A, F}, 2),
    ({B, C}, 2),
    ({B, D}, 2),
    ({B, E}, 2),
    ({B, F}, 2),
    ({C, D}, 2),
    ({C, E}, 2),
    ({C, F}, 2),
    ({D, E}, 2),
    ({D, F}, 2),
    ({E, F}, 2),
    ({A, B, C}, 2),
    ({A, B, D}, 2),
    ({A, B, E}, 3),
    ({A, B, F}, 3),
    ({A, C, D}, 3),
    ({A, C, E}, 2),
    ({A, C, F}, 3),
    ({A, D, E}, 3),
    ({A, D, F}, 3),
    ({A, E, F}, 3),
    ({B, C, D}, 3),
    ({B, C, E}, 3),
    ({B, C, F}, 3),
    ({B, D, E}, 3),
    ({B, D, F}, 2),
    ({B, E, F}, 3),
    ({C, D, E}, 3),
    ({C, D, F}, 3),
    ({C, E, F}, 3),
    ({D, E, F}, 3),
    ({A, B, C, D}, 2),
    ({A, B, C, E}, 2),
    ({A, B, C, F}, 3),
    ({A, B, D, E}, 3),
    ({A, B, D, F}, 2),
    ({A, B, E, F}, 3),
    ({A, C, D, E}, 3),
    ({A, C, D, F}, 3),
    ({A, C, E, F}, 3),
    ({A, D, E, F}, 3),
    ({B, C, D, E}, 3),
    ({B, C, D, F}, 3),
    ({B, C, E, F}, 3),
    ({B, D, E, F}, 3),
    ({C, D, E, F}, 3),
    ({A, B, C, D, E}, 2),
    ({A, B, C, D, F}, 2),
    ({A, B, C, E, F}, 2),
    ({A, B, D, E, F}, 2),
    ({A, C, D, E, F}, 2),
    ({B, C, D, E, F}, 2),
    ({A, B, C, D, E, F}, 1)]

/-- The listed value of an `O`-free label set (`0` for the empty set). -/
def lookup207 (I : Finset L7) : ℕ :=
  ((row207.find? fun p => decide (p.1 = I)).map Prod.snd).getD 0

/-- The He–Hubeny–Rota six-party entropy vector #207 on all `128` label sets, with the values of
sets containing `O` fixed by purity. -/
def S207N (I : Finset L7) : ℕ := if O ∈ I then lookup207 Iᶜ else lookup207 I

/-- The table lists every nonempty subset of `ABCDEF` exactly once. -/
theorem row207_covers : (row207.map Prod.fst).Nodup ∧
    ∀ I : Finset L7, O ∉ I → I ≠ ∅ → I ∈ row207.map Prod.fst := by decide +kernel

/-- `S207N` agrees with the table on every listed set. -/
theorem S207N_eq_row207 : ∀ p ∈ row207, S207N p.1 = p.2 := by decide +kernel

/-- `S207N` is purification-symmetric. -/
theorem S207N_compl : ∀ I : Finset L7, S207N Iᶜ = S207N I := by decide +kernel

/-- Ring position of each label: `A, B, D, F, O, E, C` ↦ `0, …, 6`. -/
def pos : L7 → ZMod 7
  | A => 0 | B => 1 | D => 2 | F => 3 | O => 4 | E => 5 | C => 6

/-- The label at each ring position. -/
def lab (i : ZMod 7) : L7 := [A, B, D, F, O, E, C].getD i.val A

theorem lab_pos : ∀ l : L7, lab (pos l) = l := by decide +kernel

theorem pos_lab : ∀ i : ZMod 7, pos (lab i) = i := by decide +kernel

theorem mem_image_lab (Q : Finset (ZMod 7)) (l : L7) : l ∈ Q.image lab ↔ pos l ∈ Q := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    rwa [pos_lab]
  · intro h
    exact Finset.mem_image.mpr ⟨pos l, h, lab_pos l⟩

/-- On the ring, `S207` has the profile of `no_tree_ring`. -/
theorem ring207_a : ∀ i : ZMod 7, S207N (({i} : Finset (ZMod 7)).image lab) = 1 := by
  decide +kernel

theorem ring207_b : ∀ i : ZMod 7, S207N (({i, i + 1} : Finset (ZMod 7)).image lab) = 2 := by
  decide +kernel

theorem ring207_c : ∀ i : ZMod 7,
    S207N (({i - 1, i, i + 1} : Finset (ZMod 7)).image lab) = 2 := by
  decide +kernel

theorem ring207_d : ∀ t : ZMod 7,
    S207N (({t, t + 2, t + 3} : Finset (ZMod 7)).image lab) = 3 := by
  decide +kernel

/-- **He–Hubeny–Rota ray #207 has no finite weighted-tree realization.** No finite tree with
edge weights that are nonnegative on its edges, and with a partial colouring of its vertices by
the seven labels (labels may repeat or be unused), has minimum cut `λ · S207(I)` for every label
set `I`, for any `λ > 0`. -/
theorem no_tree_ray207 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (c : V → Option L7) (lam : ℝ) (hlam : 0 < lam)
    (hS : ∀ I : Finset L7, IsLeast {x | ∃ U : Finset V,
      (∀ v l, c v = some l → (v ∈ U ↔ l ∈ I)) ∧ x = cut G w U} (lam * S207N I)) : False := by
  -- weights off the edges never enter a cut; make them nonnegative
  obtain ⟨w', hw'⟩ : ∃ w' : Sym2 V → ℝ, w' = fun e => max (w e) 0 := ⟨_, rfl⟩
  have hw'0 : ∀ e, 0 ≤ w' e := fun e => by rw [hw']; exact le_max_right _ _
  have hcut : ∀ U : Finset V, cut G w' U = cut G w U := by
    intro U
    unfold cut
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rw [hw']
      exact max_eq_left (hw _ h.2.2)
    · rfl
  have key : ∀ (Q : Finset (ZMod 7)) (U : Finset V),
      (∀ v k, (c v).map pos = some k → (v ∈ U ↔ k ∈ Q)) ↔
        (∀ v l, c v = some l → (v ∈ U ↔ l ∈ Q.image lab)) := by
    intro Q U
    constructor
    · intro h v l hl
      rw [h v (pos l) (by rw [hl]; rfl), mem_image_lab]
    · intro h v k hk
      cases hcv : c v with
      | none => rw [hcv] at hk; exact absurd hk (by simp)
      | some l =>
        rw [hcv] at hk
        have hk' : pos l = k := Option.some.inj hk
        rw [h v l hcv, mem_image_lab, hk']
  refine no_tree_ring 7 le_rfl G hG w' hw'0 (fun v => (c v).map pos) lam hlam
    (fun Q => lam * S207N (Q.image lab)) (fun Q => ?_) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun t => ?_)
  · have hset : {x | ∃ U : Finset V,
        (∀ v k, (c v).map pos = some k → (v ∈ U ↔ k ∈ Q)) ∧ x = cut G w' U} =
        {x | ∃ U : Finset V,
          (∀ v l, c v = some l → (v ∈ U ↔ l ∈ Q.image lab)) ∧ x = cut G w U} := by
      ext x
      constructor
      · rintro ⟨U, hU, rfl⟩
        exact ⟨U, (key Q U).mp hU, hcut U⟩
      · rintro ⟨U, hU, rfl⟩
        exact ⟨U, (key Q U).mpr hU, (hcut U).symm⟩
    show IsLeast {x | ∃ U : Finset V,
        (∀ v k, (c v).map pos = some k → (v ∈ U ↔ k ∈ Q)) ∧ x = cut G w' U}
      (lam * S207N (Q.image lab))
    rw [hset]
    exact hS (Q.image lab)
  · show lam * (S207N (({i} : Finset (ZMod 7)).image lab) : ℝ) = lam
    rw [ring207_a i]
    norm_num
  · show lam * (S207N (({i, i + 1} : Finset (ZMod 7)).image lab) : ℝ) = 2 * lam
    rw [ring207_b i]
    push_cast
    ring
  · show lam * (S207N (({i - 1, i, i + 1} : Finset (ZMod 7)).image lab) : ℝ) = 2 * lam
    rw [ring207_c i]
    push_cast
    ring
  · show lam * (S207N (({t, t + 2, t + 3} : Finset (ZMod 7)).image lab) : ℝ) = 3 * lam
    rw [ring207_d t]
    push_cast
    ring

end RingObs
