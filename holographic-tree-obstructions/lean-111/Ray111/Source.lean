module

public import Ray111.Data

/-!
# `S111` is row 111 of Rota's catalogue

`row111` is line 111 of `n=6/rays.txt` in Max Rota's catalogue of SSA-compatible extreme rays of
the six-party subadditivity cone, pinned at commit `e973df6e0aa6d1c8e551b13f1998defdd24e2686`
(file SHA-256 `4e39168b0d21e1723e98ea3c9c4f08b4c90c573519b47db257baab5079833344`).
The file lists the 63 nonempty subsets of `ABCDEF` by size, and lexicographically within a size;
the values of sets containing the purifier `O` are fixed by purity, `S(I) = S(Iᶜ)`.
`checks/row_matches_source.py` compares this table with the source file byte for byte.

All three facts are checked by kernel evaluation (`decide +kernel`).
-/

@[expose] public section

namespace Ray111

open Label

/-- Line 111 of Rota's `n=6/rays.txt`, paired with the subsets it is listed against. -/
def row111 : List (Finset Label × ℕ) := [
    ({A}, 1),
    ({B}, 1),
    ({C}, 2),
    ({D}, 2),
    ({E}, 2),
    ({F}, 2),
    ({A, B}, 2),
    ({A, C}, 3),
    ({A, D}, 3),
    ({A, E}, 3),
    ({A, F}, 3),
    ({B, C}, 3),
    ({B, D}, 3),
    ({B, E}, 3),
    ({B, F}, 3),
    ({C, D}, 4),
    ({C, E}, 4),
    ({C, F}, 4),
    ({D, E}, 4),
    ({D, F}, 4),
    ({E, F}, 4),
    ({A, B, C}, 4),
    ({A, B, D}, 4),
    ({A, B, E}, 4),
    ({A, B, F}, 4),
    ({A, C, D}, 5),
    ({A, C, E}, 5),
    ({A, C, F}, 5),
    ({A, D, E}, 5),
    ({A, D, F}, 5),
    ({A, E, F}, 5),
    ({B, C, D}, 5),
    ({B, C, E}, 5),
    ({B, C, F}, 5),
    ({B, D, E}, 5),
    ({B, D, F}, 5),
    ({B, E, F}, 5),
    ({C, D, E}, 4),
    ({C, D, F}, 4),
    ({C, E, F}, 6),
    ({D, E, F}, 6),
    ({A, B, C, D}, 4),
    ({A, B, C, E}, 4),
    ({A, B, C, F}, 6),
    ({A, B, D, E}, 6),
    ({A, B, D, F}, 6),
    ({A, B, E, F}, 6),
    ({A, C, D, E}, 5),
    ({A, C, D, F}, 5),
    ({A, C, E, F}, 5),
    ({A, D, E, F}, 5),
    ({B, C, D, E}, 5),
    ({B, C, D, F}, 5),
    ({B, C, E, F}, 5),
    ({B, D, E, F}, 5),
    ({C, D, E, F}, 4),
    ({A, B, C, D, E}, 4),
    ({A, B, C, D, F}, 4),
    ({A, B, C, E, F}, 4),
    ({A, B, D, E, F}, 4),
    ({A, C, D, E, F}, 3),
    ({B, C, D, E, F}, 3),
    ({A, B, C, D, E, F}, 2)]

/-- `S111` takes the listed value on each of the 63 listed subsets. -/
theorem S111N_eq_row111 : ∀ p ∈ row111, S111N p.1 = p.2 := by decide +kernel

/-- The table lists every nonempty subset of `ABCDEF` exactly once. -/
theorem row111_covers : (row111.map Prod.fst).Nodup ∧
    ∀ I : Finset Label, O ∉ I → I ≠ ∅ → I ∈ row111.map Prod.fst := by decide +kernel

/-- `S111` is purification-symmetric, so its values on sets containing `O` are the ones fixed by
purity from the table. -/
theorem S111N_compl : ∀ I : Finset Label, S111N Iᶜ = S111N I := by decide +kernel

/-- `S111` of the empty set is zero. -/
theorem S111N_empty : S111N ∅ = 0 := by decide +kernel

end Ray111
