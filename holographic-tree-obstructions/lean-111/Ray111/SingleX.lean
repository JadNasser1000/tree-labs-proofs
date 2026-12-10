module

public import Ray111.Piece

/-!
# Lemma 2: a single X vertex cannot root the five-party ray

No forest piece whose only X-coloured vertex is `r` realizes a positive multiple of the ray.
The proof is a descent on the number of edges: split at `r` (extremality), then move the pin
from `r` to its unique neighbour (pinning rigidity).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Ray111

open Finset Label

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem xr_not (a b : Bool) : xr (!a) (!b) = xr a b := by cases a <;> cases b <;> rfl

theorem cutWeight_not (F : Finset (Sym2 V)) (w : Sym2 V → ℝ) (σ : V → Bool) :
    cutWeight F w (fun v => !σ v) = cutWeight F w σ := by
  unfold cutWeight
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y => simp [xr_not]

theorem no_single_X.{u} (hcyc : CyclicFiveValid.{u}) {V : Type u} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) :
    ∀ (n : ℕ) (F : Finset (Sym2 V)) (c : V → Option Label) (r : V) (k : ℝ),
      F.card ≤ n → Forest F → (∀ e ∈ F, 0 ≤ w e) → (∀ v, IsX (c v) → v = r) → 0 < k →
      RayK F w c k → False := by
  intro n
  induction n with
  | zero =>
    intro F c r k hcard _ _ _ hk hR
    have hF0 : F = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    have := zvec31_le_zero (w := w) (F := F) (c := c) (by simp [hF0])
    rw [hR.at31] at this
    linarith
  | succ n ih =>
    intro F c r k hcard hF hw hX hk hR
    by_cases hedge : ∃ e ∈ F, r ∈ e
    swap
    · have := zvec31_le_zero (w := w) (F := F) (c := c) (fun e he x hx hxX =>
        hedge ⟨e, he, hX x hxX ▸ hx⟩)
      rw [hR.at31] at this
      linarith
    obtain ⟨e, he, hre⟩ := hedge
    obtain ⟨u, rfl⟩ : ∃ u, e = s(r, u) := ⟨Sym2.Mem.other hre, (Sym2.other_spec hre).symm⟩
    by_cases hr : IsX (c r)
    swap
    · have := zvec31_le_zero (w := w) (F := F) (c := c) (fun e he x hx hxX =>
        hr (hX x hxX ▸ hxX))
      rw [hR.at31] at this
      linarith
    obtain ⟨F₁, F₂, hU, hd, he1, hsh, honly, -⟩ := exists_split_at hF he
    subst hU
    have hcr : c r ≠ none := fun h => not_isX_none (h ▸ hr)
    obtain ⟨k₁, k₂, hk₁, hk₂, hsum, hR₁, hR₂⟩ :=
      ray_split hw hd (fun v h1 h2 => by rw [hsh v h1 h2]; exact hcr) hR
    have hcardU : (F₁ ∪ F₂).card = F₁.card + F₂.card := Finset.card_union_of_disjoint hd
    have hF₁pos : 0 < F₁.card := Finset.card_pos.2 ⟨_, he1⟩
    by_cases hk2 : 0 < k₂
    · exact ih F₂ c r k₂ (by omega) (hF.mono Finset.subset_union_right)
        (fun e he => hw e (Finset.mem_union_right _ he)) hX hk2 hR₂
    have hk₁k : k₁ = k := by linarith
    subst hk₁k
    have hF₁ : Forest F₁ := hF.mono Finset.subset_union_left
    have hw₁ : ∀ e ∈ F₁, 0 ≤ w e := fun e he => hw e (Finset.mem_union_left _ he)
    have hne : r ≠ u := hF₁.ne he1
    set F' := F₁.erase s(r, u) with hF'
    have hF'sub : F' ⊆ F₁ := Finset.erase_subset _ _
    have hw' : ∀ e ∈ F', 0 ≤ w e := fun e he => hw₁ e (hF'sub he)
    have hr' : ∀ e ∈ F', r ∉ e := by
      intro e he hre
      obtain ⟨hne', hmem⟩ := Finset.mem_erase.1 he
      exact hne' (honly e hmem hre)
    have hcard' : F'.card ≤ n := by
      have : F'.card = F₁.card - 1 := Finset.card_erase_of_mem he1
      omega
    cases hcu : c u with
    | some l =>
      -- the neighbour is a heavy terminal: the edge splits off and carries nothing
      have hsplit : insert s(r, u) F' = F₁ := Finset.insert_erase he1
      have hd' : Disjoint ({s(r, u)} : Finset (Sym2 V)) F' := by
        rw [Finset.disjoint_singleton_left]; exact Finset.notMem_erase _ _
      have hU' : ({s(r, u)} : Finset (Sym2 V)) ∪ F' = F₁ := by
        rw [← hsplit, Finset.insert_eq]
      rw [← hU'] at hR₁ hw₁
      obtain ⟨k', k'', hk', hk'', hsum', hRe, hR'⟩ := ray_split hw₁ hd' (by
        rintro v ⟨e, he, hv⟩ ⟨e', he', hv'⟩
        rw [Finset.mem_singleton] at he
        subst he
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact absurd hv' (hr' e' he')
        · rw [hcu]; simp) hR₁
      have hk'0 : k' ≤ 0 := single_edge_ray_le_zero hcr (by rw [hcu]; simp) hRe
      have := zvec31_le_zero (w := w) (F := F') (c := c) (fun e he x hx hxX =>
        hr' e he (hX x hxX ▸ hx))
      rw [hR'.at31] at this
      linarith
    | none =>
      classical
      let c' : V → Option Label := Function.update (Function.update c r none) u (some A)
      have hc'u : c' u = some A := by simp [c']
      have hc'r : c' r = none := by simp [c', hne]
      have hc'o : ∀ v, v ≠ u → v ≠ r → c' v = c v := by
        intro v h1 h2; simp [c', h1, h2]
      have hsplitcut : ∀ σ : V → Bool,
          cutWeight F₁ w σ = (xr (σ r) (σ u) : ℝ) * w s(r, u) + cutWeight F' w σ :=
        fun σ => cutWeight_erase_add he1 σ
      -- (a) the pinned vector dominates
      have dom : ∀ m < 32, k₁ * ray m ≤ zvec F' w c' m := by
        intro m hm
        obtain ⟨σ', hσ', e'⟩ := exists_opt F' w c' (sub m)
        let σ : V → Bool := Function.update σ' r false
        have hσ : Respects c (sub m) σ := by
          intro v l hv
          by_cases hvr : v = r
          · subst hvr
            have : l ∉ sub m := not_mem_sub_of_isX (hv ▸ hr) m
            simp [σ, this]
          · have hvu : v ≠ u := by rintro rfl; rw [hcu] at hv; cases hv
            simp only [σ, Function.update_of_ne hvr]
            exact hσ' v l (by rw [hc'o v hvu hvr]; exact hv)
        have hσu : σ u = false := by
          simp only [σ, Function.update_of_ne (Ne.symm hne)]
          rw [hσ' u A hc'u]; simp [A_notMem_sub]
        have hσr : σ r = false := by simp [σ]
        have hcut : cutWeight F' w σ = cutWeight F' w σ' :=
          cutWeight_congr fun e he x hx => by
            have : x ≠ r := by rintro rfl; exact hr' e he hx
            simp [σ, this]
        have := minCut_le (F := F₁) (w := w) hσ
        rw [hsplitcut, hσu, hσr, hcut, e'] at this
        rw [← hR₁ m hm]
        simpa [zvec] using this
      -- (b) the two alternatives for the old spin of `u`
      have alt : ∀ m < 32, zvec F' w c' m ≤ k₁ * ray m ∨
          w s(r, u) + zvec F' w c' (31 - m) ≤ k₁ * ray m := by
        intro m hm
        obtain ⟨σ, hσ, e⟩ := exists_opt F₁ w c (sub m)
        have e : cutWeight F₁ w σ = k₁ * ray m := by rw [e]; exact hR₁ m hm
        have hσr : σ r = false := by
          obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hcr
          rw [hσ r l hl]
          simp [not_mem_sub_of_isX (hl ▸ hr) m]
        cases hσu : σ u with
        | false =>
          left
          have hσ' : Respects c' (sub m) σ := by
            intro v l hv
            by_cases hvu : v = u
            · subst hvu
              rw [hc'u] at hv; cases hv
              simp [hσu, A_notMem_sub]
            · by_cases hvr : v = r
              · subst hvr; rw [hc'r] at hv; cases hv
              · exact hσ v l (by rw [← hc'o v hvu hvr]; exact hv)
          calc zvec F' w c' m ≤ cutWeight F' w σ := minCut_le hσ'
            _ ≤ cutWeight F₁ w σ := cutWeight_mono hF'sub hw₁ σ
            _ = _ := e
        | true =>
          right
          have hσ' : Respects c' (sub (31 - m)) (fun v => !σ v) := by
            intro v l hv
            by_cases hvu : v = u
            · subst hvu
              rw [hc'u] at hv; cases hv
              simp [hσu, A_notMem_sub]
            · by_cases hvr : v = r
              · subst hvr; rw [hc'r] at hv; cases hv
              · have hv' : c v = some l := by rw [← hc'o v hvu hvr]; exact hv
                have hnx : ¬ IsX (some l) := fun hx => hvr (hX v (hv' ▸ hx))
                have h31 : l ∈ sub 31 := mem_sub31_of_not_isX hnx
                show (!σ v) = decide (l ∈ sub (31 - m))
                rw [hσ v l hv', ← sub_compl m hm]
                simp [Finset.mem_sdiff, h31]
          have h1 : zvec F' w c' (31 - m) ≤ cutWeight F' w σ := by
            rw [← cutWeight_not]; exact minCut_le hσ'
          have h2 := hsplitcut σ
          rw [hσr, hσu] at h2
          have : (xr false true : ℝ) = 1 := by simp [xr]
          rw [this] at h2
          linarith
      -- (c) the edge weight is positive
      have hwk : k₁ ≤ w s(r, u) := by
        let σ : V → Bool := fun v => decide (v ≠ r)
        have hσ : Respects c (sub 31) σ := by
          intro v l hv
          by_cases hvr : v = r
          · subst hvr
            simp [σ, not_mem_sub_of_isX (hv ▸ hr) 31]
          · have hnx : ¬ IsX (some l) := fun hx => hvr (hX v (hv ▸ hx))
            simp [σ, hvr, mem_sub31_of_not_isX hnx]
        have hcut : cutWeight F' w σ = cutWeight F' w (fun _ => true) :=
          cutWeight_congr fun e he x hx => by
            have : x ≠ r := by rintro rfl; exact hr' e he hx
            simp [σ, this]
        have := minCut_le (F := F₁) (w := w) hσ
        rw [hsplitcut, hcut, cutWeight_const] at this
        have h31 := hR₁.at31
        unfold zvec at h31
        rw [h31] at this
        simpa [σ, xr, Ne.symm hne] using this
      have fixed : ∀ m < 32, rayN m ≤ rayN (31 - m) → zvec F' w c' m = k₁ * ray m := by
        intro m hm hray
        refine le_antisymm ?_ (dom m hm)
        rcases alt m hm with h | h
        · exact h
        · exfalso
          have h1 := dom (31 - m) (by omega)
          have h2 : ray m ≤ ray (31 - m) := by unfold ray; exact_mod_cast hray
          have h3 : k₁ * ray m ≤ k₁ * ray (31 - m) := mul_le_mul_of_nonneg_left h2 hk.le
          linarith
      have hR' : RayK F' w c' k₁ := pin_rigidity F' w hw' c' hcyc k₁ dom fixed
      refine ih F' c' u k₁ hcard' (hF₁.mono hF'sub) hw' ?_ hk hR'
      intro v hv
      by_contra hvu
      by_cases hvr : v = r
      · subst hvr; rw [hc'r] at hv; exact not_isX_none hv
      · rw [hc'o v hvu hvr] at hv; exact hvr (hX v hv)

end Ray111
