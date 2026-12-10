module

public import Ray111.SingleX

/-!
# The outermost X vertex

A coarse piece (colours `A`, `B` both read as the exterior label `X`) that realizes a positive
multiple of the five-party ray, has positive weights, no heavy–heavy edge and whose heavy
singleton values are attained by cutting at the heavy terminals, must contain an *uncoloured*
vertex `y` with an edge `s(y, q)` whose far side contains no heavy terminal.  The proof is a
descent on the number of edges; the base case is Lemma 2 (`no_single_X`).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Ray111

open Finset Label

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The hypotheses carried through the coarse descent. -/
structure Coarse (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) (c : V → Option Label) : Prop where
  forest : Forest F
  pos : ∀ e ∈ F, 0 < w e
  noHH : ∀ x y, s(x, y) ∈ F → ¬ (IsHeavy (c x) ∧ IsHeavy (c y))
  budget : ∀ j ∈ heavy, cutWeight F w (tau c j) ≤ minCut F w c {j}

variable {w : Sym2 V → ℝ} {c : V → Option Label}

theorem Coarse.split {F₁ F₂ : Finset (Sym2 V)} (hC : Coarse w (F₁ ∪ F₂) c) (hd : Disjoint F₁ F₂)
    (hsh : ∀ v, Touches F₁ v → Touches F₂ v → c v ≠ none) : Coarse w F₁ c ∧ Coarse w F₂ c := by
  have hbud : ∀ j ∈ heavy, cutWeight F₁ w (tau c j) ≤ minCut F₁ w c {j} ∧
      cutWeight F₂ w (tau c j) ≤ minCut F₂ w c {j} := by
    intro j hj
    have h := hC.budget j hj
    rw [cutWeight_union hd, minCut_union hd hsh] at h
    have h1 := minCut_le (F := F₁) (w := w) (respects_tau c j)
    have h2 := minCut_le (F := F₂) (w := w) (respects_tau c j)
    constructor <;> linarith
  exact ⟨⟨hC.forest.mono subset_union_left, fun e he => hC.pos e (mem_union_left _ he),
      fun x y h => hC.noHH x y (mem_union_left _ h), fun j hj => (hbud j hj).1⟩,
    ⟨hC.forest.mono subset_union_right, fun e he => hC.pos e (mem_union_right _ he),
      fun x y h => hC.noHH x y (mem_union_right _ h), fun j hj => (hbud j hj).2⟩⟩

/-- A piece with zero vector touches no heavy terminal. -/
theorem zero_piece_no_heavy {F : Finset (Sym2 V)} (hC : Coarse w F c) (hR : RayK F w c 0) :
    ∀ x, Touches F x → ¬ IsHeavy (c x) := by
  rintro x ⟨e, he, hx⟩ ⟨j, hj, hcx⟩
  obtain ⟨y, rfl⟩ : ∃ y, e = s(x, y) := ⟨Sym2.Mem.other hx, (Sym2.other_spec hx).symm⟩
  have hy : c y ≠ some j := fun h => hC.noHH x y he ⟨⟨j, hj, hcx⟩, ⟨j, hj, h⟩⟩
  obtain ⟨m, hm, hsub, -⟩ := heavy_single j hj
  have h1 := hC.budget j hj
  have h2 : minCut F w c {j} = 0 := by
    have := hR m hm
    unfold zvec at this
    rw [hsub] at this
    simpa using this
  have h3 := cutWeight_erase_add (w := w) he (tau c j)
  have h4 : 0 ≤ cutWeight (F.erase s(x, y)) w (tau c j) :=
    cutWeight_nonneg (fun e he => (hC.pos e (Finset.mem_of_mem_erase he)).le) _
  have tx : tau c j x = true := by simp [tau, hcx]
  have ty : tau c j y = false := by simp [tau, hy]
  rw [tx, ty] at h3
  have h5 : (xr true false : ℝ) = 1 := by simp [xr]
  rw [h5] at h3
  have := hC.pos _ he
  linarith

/-- The conclusion of the coarse descent. -/
def PureDart (F : Finset (Sym2 V)) (c : V → Option Label) (p₀ : V) : Prop :=
  ∃ y q, s(y, q) ∈ F ∧ c y = none ∧ p₀ ∉ Side F y q ∧ ∀ x ∈ Side F y q, ¬ IsHeavy (c x)

theorem glue_aux (w : Sym2 V → ℝ) (n : ℕ)
    (ih : ∀ (F : Finset (Sym2 V)) (c : V → Option Label) (k : ℝ) (p₀ : V), F.card ≤ n →
      Coarse w F c → 0 < k → RayK F w c k → PureDart F c p₀)
    {F F₁ F₂ : Finset (Sym2 V)} {c : V → Option Label} {k : ℝ} {t p₀ : V}
    (hU : F₁ ∪ F₂ = F) (hd : Disjoint F₁ F₂)
    (hsh : ∀ v, Touches F₁ v → Touches F₂ v → v = t) (hct : c t ≠ none)
    (hC : Coarse w F c) (hk : 0 < k) (hR : RayK F w c k)
    (hc1 : ∀ k₁, 0 < k₁ → RayK F₁ w c k₁ → F₁.card ≤ n) (hc2 : F₂.card ≤ n)
    (hp : Touches F₁ p₀ → p₀ = t) : PureDart F c p₀ := by
  subst hU
  have hw : ∀ e ∈ F₁ ∪ F₂, 0 ≤ w e := fun e he => (hC.pos e he).le
  have hshc : ∀ v, Touches F₁ v → Touches F₂ v → c v ≠ none :=
    fun v h1 h2 => by rw [hsh v h1 h2]; exact hct
  obtain ⟨k₁, k₂, hk₁, hk₂, hsum, hR₁, hR₂⟩ := ray_split hw hd hshc hR
  obtain ⟨hC₁, hC₂⟩ := hC.split hd hshc
  by_cases hk1 : 0 < k₁
  · obtain ⟨y, q, hyq, hcy, hp', hfree⟩ := ih F₁ c k₁ t (hc1 k₁ hk1 hR₁) hC₁ hk1 hR₁
    have hsub : Side (F₁ ∪ F₂) y q ⊆ Side F₁ y q := by
      intro x hx
      rcases side_union hsh hyq hx with h | ⟨ht, _⟩
      · exact h
      · exact absurd ht hp'
    refine ⟨y, q, mem_union_left _ hyq, hcy, ?_, fun x hx => hfree x (hsub hx)⟩
    intro hp0
    have h1 := hsub hp0
    have := hp (side_touched hyq h1)
    subst this
    exact hp' h1
  · have hk1' : k₁ = 0 := le_antisymm (not_lt.1 hk1) hk₁
    subst hk1'
    have hk2 : 0 < k₂ := by linarith
    obtain ⟨y, q, hyq, hcy, hp', hfree⟩ := ih F₂ c k₂ p₀ hc2 hC₂ hk2 hR₂
    have hsub := side_union (F₁ := F₂) (F₂ := F₁) (t := t) (fun v h2 h1 => hsh v h1 h2) hyq
    rw [Finset.union_comm] at hsub
    refine ⟨y, q, mem_union_right _ hyq, hcy, ?_, ?_⟩
    · intro hp0
      rcases hsub hp0 with h | ⟨ht, h1⟩
      · exact hp' h
      · have := hp h1
        subst this
        exact hp' ht
    · intro x hx
      rcases hsub hx with h | ⟨_, h1⟩
      · exact hfree x h
      · exact zero_piece_no_heavy hC₁ hR₁ x h1

theorem glue (w : Sym2 V → ℝ) (n : ℕ)
    (ih : ∀ (F : Finset (Sym2 V)) (c : V → Option Label) (k : ℝ) (p₀ : V), F.card ≤ n →
      Coarse w F c → 0 < k → RayK F w c k → PureDart F c p₀)
    {F F₁ F₂ : Finset (Sym2 V)} {c : V → Option Label} {k : ℝ} {t p₀ : V}
    (hU : F₁ ∪ F₂ = F) (hd : Disjoint F₁ F₂)
    (hsh : ∀ v, Touches F₁ v → Touches F₂ v → v = t) (hct : c t ≠ none)
    (hC : Coarse w F c) (hk : 0 < k) (hR : RayK F w c k)
    (hc1 : F₁.card ≤ n) (hc2 : F₂.card ≤ n) : PureDart F c p₀ := by
  by_cases hp : Touches F₁ p₀ → p₀ = t
  · exact glue_aux w n ih hU hd hsh hct hC hk hR (fun _ _ _ => hc1) hc2 hp
  · have hp' : Touches F₂ p₀ → p₀ = t := fun h2 => by
      by_contra hne
      exact hp fun h1 => hsh p₀ h1 h2
    exact glue_aux w n ih (by rw [Finset.union_comm]; exact hU) hd.symm
      (fun v h2 h1 => hsh v h1 h2) hct hC hk hR (fun _ _ _ => hc2) hc1 hp'

theorem exists_pure_dart (hcyc : CyclicFiveValid.{u}) (w : Sym2 V → ℝ) :
    ∀ (n : ℕ) (F : Finset (Sym2 V)) (c : V → Option Label) (k : ℝ) (p₀ : V), F.card ≤ n →
      Coarse w F c → 0 < k → RayK F w c k → PureDart F c p₀ := by
  intro n
  induction n with
  | zero =>
    intro F c k p₀ hcard _ hk hR
    have hF0 : F = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    have := zvec31_le_zero (w := w) (F := F) (c := c) (by simp [hF0])
    rw [hR.at31] at this
    linarith
  | succ n ih =>
    intro F c k p₀ hcard hC hk hR
    have hw : ∀ e ∈ F, 0 ≤ w e := fun e he => (hC.pos e he).le
    by_cases h1 : ∃ t, c t ≠ none ∧ ∃ e ∈ F, ∃ e' ∈ F, t ∈ e ∧ t ∈ e' ∧ e ≠ e'
    · obtain ⟨t, hct, e, he, e', he', hte, hte', hne⟩ := h1
      obtain ⟨x, rfl⟩ : ∃ x, e = s(t, x) := ⟨Sym2.Mem.other hte, (Sym2.other_spec hte).symm⟩
      obtain ⟨F₁, F₂, hU, hd, he1, hsh, -, hrest⟩ := exists_split_at hC.forest he
      have he'2 : e' ∈ F₂ := hrest e' he' hte' (Ne.symm hne)
      have hcardU : F.card = F₁.card + F₂.card := by
        rw [← hU]; exact Finset.card_union_of_disjoint hd
      have h1pos : 0 < F₁.card := Finset.card_pos.2 ⟨_, he1⟩
      have h2pos : 0 < F₂.card := Finset.card_pos.2 ⟨_, he'2⟩
      exact glue w n ih hU hd hsh hct hC hk hR (by omega) (by omega)
    · have hdeg : ∀ t, c t ≠ none → ∀ e ∈ F, ∀ e' ∈ F, t ∈ e → t ∈ e' → e = e' := by
        intro t hct e he e' he' hte hte'
        by_contra hne
        exact h1 ⟨t, hct, e, he, e', he', hte, hte', hne⟩
      by_cases hXt : ∃ q, IsX (c q) ∧ q ≠ p₀ ∧ Touches F q
      · obtain ⟨q, hqX, hqp, e, he, hqe⟩ := hXt
        obtain ⟨y, rfl⟩ : ∃ y, e = s(y, q) :=
          ⟨Sym2.Mem.other hqe, by rw [Sym2.eq_swap]; exact (Sym2.other_spec hqe).symm⟩
        have hcq : c q ≠ none := fun h => not_isX_none (h ▸ hqX)
        by_cases hcy : c y = none
        · have hleaf : Side F y q ⊆ {q} :=
            side_leaf fun e' he' hq' => hdeg q hcq e' he' _ he hq' (Sym2.mem_mk_right _ _)
          refine ⟨y, q, he, hcy, fun h => hqp (hleaf h).symm, fun x hx => ?_⟩
          rw [hleaf hx]
          exact hqX.not_heavy
        · have hU : ({s(y, q)} : Finset (Sym2 V)) ∪ F.erase s(y, q) = F := by
            rw [← Finset.insert_eq]; exact Finset.insert_erase he
          have hd : Disjoint ({s(y, q)} : Finset (Sym2 V)) (F.erase s(y, q)) := by
            rw [Finset.disjoint_singleton_left]; exact Finset.notMem_erase _ _
          have hsh : ∀ v, Touches ({s(y, q)} : Finset (Sym2 V)) v →
              Touches (F.erase s(y, q)) v → v = y := by
            rintro v ⟨e1, he1, hv1⟩ ⟨e2, he2, hv2⟩
            rw [Finset.mem_singleton] at he1
            subst he1
            obtain ⟨hne2, hmem2⟩ := Finset.mem_erase.1 he2
            have hcv : c v ≠ none := by
              rcases Sym2.mem_iff.1 hv1 with rfl | rfl <;> assumption
            exact absurd (hdeg v hcv e2 hmem2 _ he hv2 hv1) hne2
          have hcard2 : (F.erase s(y, q)).card ≤ n := by
            have := Finset.card_erase_of_mem he
            omega
          refine glue_aux w n ih hU hd hsh hcy hC hk hR
            (fun k₁ hk₁ hR₁ => absurd (single_edge_ray_le_zero hcy hcq hR₁) (not_le.2 hk₁))
            hcard2 ?_
          rintro ⟨e1, he1, hv1⟩
          rw [Finset.mem_singleton] at he1
          subst he1
          rcases Sym2.mem_iff.1 hv1 with rfl | rfl
          · rfl
          · exact absurd rfl hqp
      · classical
        let c'' : V → Option Label := fun v => if Touches F v then c v else none
        have hc'' : ∀ v, Touches F v → c'' v = c v := fun v hv => by simp [c'', hv]
        have hR'' : RayK F w c'' k := by
          intro m hm
          unfold zvec
          rw [minCut_congr_colour hc'']
          exact hR m hm
        refine (no_single_X hcyc w (n + 1) F c'' p₀ k hcard hC.forest hw ?_ hk hR'').elim
        intro v hv
        by_contra hvp
        by_cases ht : Touches F v
        · rw [hc'' v ht] at hv
          exact hXt ⟨v, hv, hvp, ht⟩
        · have : c'' v = none := by simp [c'', ht]
          rw [this] at hv
          exact not_isX_none hv

end Ray111
