module

public import RingObstruction.Main

/-!
# The cycle model satisfies the hypotheses

Bulk vertices `inl i` (`i : ZMod n`) joined in an `n`-cycle, one terminal `inr i` of colour `i`
attached to `inl i`, all weights 1. For `n ≥ 7` its minimum cuts are 1 on single labels, 2 on
adjacent pairs, 2 on windows of three consecutive labels and 3 on the triples `{t, t+2, t+3}`.
-/

@[expose] public section

namespace RingObs

open Finset

section unit

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cut_unit (U : Finset V) : cut G (fun _ => 1) U =
    ((univ.filter fun e : V × V => e.1 ∈ U ∧ e.2 ∉ U ∧ G.Adj e.1 e.2).card : ℝ) := by
  have := Fintype.sum_prod_type'
    (fun a b : V => if a ∈ U ∧ b ∉ U ∧ G.Adj a b then (1 : ℝ) else 0)
  unfold cut
  rw [← this, sum_boole]

theorem cut_unit_ge (U : Finset V) (P : Finset (V × V))
    (hP : ∀ e ∈ P, e.1 ∈ U ∧ e.2 ∉ U ∧ G.Adj e.1 e.2) :
    (P.card : ℝ) ≤ cut G (fun _ => 1) U := by
  rw [cut_unit]
  exact_mod_cast card_le_card fun e he => mem_filter.mpr ⟨mem_univ _, hP e he⟩

theorem cut_unit_le (U : Finset V) (P : Finset (V × V))
    (hP : ∀ a b, a ∈ U → b ∉ U → G.Adj a b → (a, b) ∈ P) :
    cut G (fun _ => 1) U ≤ (P.card : ℝ) := by
  rw [cut_unit]
  exact_mod_cast card_le_card fun e he => by
    rw [mem_filter] at he
    exact hP e.1 e.2 he.2.1 he.2.2.1 he.2.2.2

end unit

variable (n : ℕ)

/-- Vertices of the cycle model: `inl i` is the bulk vertex `i`, `inr i` its terminal. -/
abbrev CycV := ZMod n ⊕ ZMod n

/-- Generating relation: cycle edges `i → i+1` and pendant edges `inl i → inr i`. -/
def cycRel : CycV n → CycV n → Prop
  | .inl i, .inl j => j = i + 1
  | .inl i, .inr j => i = j
  | _, _ => False

/-- The `n`-cycle with one pendant terminal per vertex. -/
def cycG : SimpleGraph (CycV n) := SimpleGraph.fromRel (cycRel n)

noncomputable instance : DecidableRel (cycG n).Adj := Classical.decRel _

/-- Terminal `inr i` has colour `i`; bulk vertices are uncoloured. -/
def cycCol : CycV n → Option (ZMod n)
  | .inl _ => none
  | .inr i => some i

variable {n}

@[simp] theorem cycG_ll (i j : ZMod n) :
    (cycG n).Adj (.inl i) (.inl j) ↔ i ≠ j ∧ (j = i + 1 ∨ i = j + 1) := by
  simp [cycG, cycRel]

@[simp] theorem cycG_lr (i j : ZMod n) : (cycG n).Adj (.inl i) (.inr j) ↔ i = j := by
  simp [cycG, cycRel]

@[simp] theorem cycG_rl (i j : ZMod n) : (cycG n).Adj (.inr i) (.inl j) ↔ j = i := by
  simp [cycG, cycRel]

@[simp] theorem cycG_rr (i j : ZMod n) : ¬ (cycG n).Adj (.inr i) (.inr j) := by
  simp [cycG, cycRel]

variable [NeZero n]

theorem exists_exit (p : ZMod n → Prop) (hx : ∃ x, p x) (hy : ∃ y, ¬ p y) :
    ∃ i, p i ∧ ¬ p (i + 1) := by
  by_contra h
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  have hstep : ∀ i, p i → p (i + 1) := fun i hi => by
    by_contra h'
    exact h ⟨i, hi, h'⟩
  have hall : ∀ k : ℕ, p (x + k) := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have := hstep _ ih
      rwa [add_assoc, ← Nat.cast_succ] at this
  have := hall (y - x).val
  rw [ZMod.natCast_zmod_val] at this
  exact hy (by simpa using this)

/-- A side containing some but not all bulk vertices cuts two cycle edges. -/
theorem cyc_cross (U : Finset (CycV n)) (h1 : ∃ x, Sum.inl x ∈ U) (h2 : ∃ y, Sum.inl y ∉ U) :
    ∃ i j : ZMod n, (Sum.inl i ∈ U ∧ Sum.inl (i + 1) ∉ U) ∧
      (Sum.inl j ∉ U ∧ Sum.inl (j + 1) ∈ U) := by
  obtain ⟨i, hi1, hi2⟩ := exists_exit (fun x => Sum.inl x ∈ U) h1 h2
  obtain ⟨j, hj1, hj2⟩ := exists_exit (fun x => Sum.inl x ∉ U) h2
    (by obtain ⟨x, hx⟩ := h1; exact ⟨x, not_not.mpr hx⟩)
  exact ⟨i, j, ⟨hi1, hi2⟩, ⟨hj1, not_not.mp hj2⟩⟩

theorem cyc_lb_two (hn : 7 ≤ n) (U : Finset (CycV n)) (h1 : ∃ x, Sum.inl x ∈ U)
    (h2 : ∃ y, Sum.inl y ∉ U) : (2 : ℝ) ≤ cut (cycG n) (fun _ => 1) U := by
  obtain ⟨i, j, ⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := cyc_cross U h1 h2
  have h1ne : (1 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 1 (by omega) (by omega)
  have h2ne : (2 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 2 (by omega) (by omega)
  have hi : i ≠ i + 1 := fun h => h1ne (by linear_combination -h)
  have hj : j + 1 ≠ j := fun h => h1ne (by linear_combination h)
  have := cut_unit_ge (cycG n) U {(Sum.inl i, Sum.inl (i + 1)), (Sum.inl (j + 1), Sum.inl j)} (by
    intro e he
    rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨hi1, hi2, (cycG_ll _ _).mpr ⟨hi, Or.inl rfl⟩⟩
    · exact ⟨hj2, hj1, (cycG_ll _ _).mpr ⟨hj, Or.inr rfl⟩⟩)
  rw [card_pair_eq_two_iff.mpr (fun h => h2ne (by
    have e1 : i = j + 1 := Sum.inl.inj (congrArg Prod.fst h)
    have e2 : i + 1 = j := Sum.inl.inj (congrArg Prod.snd h)
    linear_combination e2 - e1))] at this
  calc (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    _ ≤ _ := this

theorem cyc_lb_three (hn : 7 ≤ n) (U : Finset (CycV n)) (h1 : ∃ x, Sum.inl x ∈ U)
    (h2 : ∃ y, Sum.inl y ∉ U) (h3 : ∃ x : ZMod n, ¬ (Sum.inl x ∈ U ↔ Sum.inr x ∈ U)) :
    (3 : ℝ) ≤ cut (cycG n) (fun _ => 1) U := by
  obtain ⟨i, j, ⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := cyc_cross U h1 h2
  obtain ⟨x, hx⟩ := h3
  have h1ne : (1 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 1 (by omega) (by omega)
  have h2ne : (2 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 2 (by omega) (by omega)
  have hi : i ≠ i + 1 := fun h => h1ne (by linear_combination -h)
  have hj : j + 1 ≠ j := fun h => h1ne (by linear_combination h)
  have h12 : ((Sum.inl i, Sum.inl (i + 1)) : CycV n × CycV n) ≠ (Sum.inl (j + 1), Sum.inl j) :=
    fun h => h2ne (by
      have e1 : i = j + 1 := Sum.inl.inj (congrArg Prod.fst h)
      have e2 : i + 1 = j := Sum.inl.inj (congrArg Prod.snd h)
      linear_combination e2 - e1)
  obtain ⟨e, he1, he2, he3, hne1, hne2⟩ : ∃ e : CycV n × CycV n,
      e.1 ∈ U ∧ e.2 ∉ U ∧ (cycG n).Adj e.1 e.2 ∧
      (Sum.inl i, Sum.inl (i + 1)) ≠ e ∧ (Sum.inl (j + 1), Sum.inl j) ≠ e := by
    by_cases hxl : Sum.inl x ∈ U
    · refine ⟨(Sum.inl x, Sum.inr x), hxl, fun h => hx ⟨fun _ => h, fun _ => hxl⟩,
        (cycG_lr _ _).mpr rfl, ?_, ?_⟩ <;> simp
    · have hxr : Sum.inr x ∈ U := by
        by_contra h
        exact hx ⟨fun h' => absurd h' hxl, fun h' => absurd h' h⟩
      refine ⟨(Sum.inr x, Sum.inl x), hxr, hxl, (cycG_rl _ _).mpr rfl, ?_, ?_⟩ <;> simp
  have := cut_unit_ge (cycG n) U {(Sum.inl i, Sum.inl (i + 1)), (Sum.inl (j + 1), Sum.inl j), e} (by
    intro e' he'
    simp only [mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl | rfl
    · exact ⟨hi1, hi2, (cycG_ll _ _).mpr ⟨hi, Or.inl rfl⟩⟩
    · exact ⟨hj2, hj1, (cycG_ll _ _).mpr ⟨hj, Or.inr rfl⟩⟩
    · exact ⟨he1, he2, he3⟩)
  rw [card_eq_three.mpr ⟨_, _, _, h12, hne1, hne2, rfl⟩] at this
  calc (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    _ ≤ _ := this

theorem cyc_lb_out (U : Finset (CycV n)) (Q : Finset (ZMod n))
    (hU : ∀ k : ZMod n, Sum.inr k ∈ U ↔ k ∈ Q) (hout : ∀ x : ZMod n, Sum.inl x ∉ U) :
    (Q.card : ℝ) ≤ cut (cycG n) (fun _ => 1) U := by
  have hinj : Function.Injective (fun k : ZMod n => ((Sum.inr k, Sum.inl k) : CycV n × CycV n)) :=
    fun a b h => Sum.inr.inj (congrArg Prod.fst h)
  rw [← card_image_of_injective Q hinj]
  refine cut_unit_ge (cycG n) U _ fun e he => ?_
  obtain ⟨k, hk, rfl⟩ := mem_image.mp he
  exact ⟨(hU k).mpr hk, hout k, (cycG_rl _ _).mpr rfl⟩

theorem cyc_lb_in (U : Finset (CycV n)) (Q : Finset (ZMod n))
    (hU : ∀ k : ZMod n, Sum.inr k ∈ U ↔ k ∈ Q) (hin : ∀ x : ZMod n, Sum.inl x ∈ U) :
    ((n - Q.card : ℕ) : ℝ) ≤ cut (cycG n) (fun _ => 1) U := by
  have hinj : Function.Injective (fun k : ZMod n => ((Sum.inl k, Sum.inr k) : CycV n × CycV n)) :=
    fun a b h => Sum.inl.inj (congrArg Prod.fst h)
  have hcard : Qᶜ.card = n - Q.card := by rw [card_compl, ZMod.card]
  rw [← hcard, ← card_image_of_injective Qᶜ hinj]
  refine cut_unit_ge (cycG n) U _ fun e he => ?_
  obtain ⟨k, hk, rfl⟩ := mem_image.mp he
  exact ⟨hin k, fun h => (mem_compl.mp hk) ((hU k).mp h), (cycG_lr _ _).mpr rfl⟩

/-- Lower bound `m ≤ 2` for label sets with at least `m` labels inside and outside. -/
theorem cyc_lb_gen (hn : 7 ≤ n) (U : Finset (CycV n)) (Q : Finset (ZMod n))
    (hU : ∀ k : ZMod n, Sum.inr k ∈ U ↔ k ∈ Q) (m : ℕ) (hm1 : m ≤ Q.card)
    (hm2 : m ≤ n - Q.card) (hm3 : m ≤ 2) : (m : ℝ) ≤ cut (cycG n) (fun _ => 1) U := by
  by_cases h1 : ∃ x : ZMod n, Sum.inl x ∈ U
  · by_cases h2 : ∃ y : ZMod n, Sum.inl y ∉ U
    · refine le_trans ?_ (cyc_lb_two hn U h1 h2)
      exact_mod_cast hm3
    · refine le_trans ?_ (cyc_lb_in U Q hU fun x => by
        by_contra h; exact h2 ⟨x, h⟩)
      exact_mod_cast hm2
  · refine le_trans ?_ (cyc_lb_out U Q hU fun x hx => h1 ⟨x, hx⟩)
    exact_mod_cast hm1

/-- The side consisting of the terminals with colour in `Q` costs at most `|Q|`. -/
theorem cyc_ub_term (Q : Finset (ZMod n)) : ∃ U : Finset (CycV n),
    (∀ v k, cycCol n v = some k → (v ∈ U ↔ k ∈ Q)) ∧
      cut (cycG n) (fun _ => 1) U ≤ (Q.card : ℝ) := by
  refine ⟨Q.image Sum.inr, ?_, ?_⟩
  · rintro (x | x) k h
    · simp [cycCol] at h
    · simp only [cycCol, Option.some.injEq] at h
      subst h
      simp
  · refine le_trans (cut_unit_le (cycG n) _
      (Q.image fun k : ZMod n => ((Sum.inr k, Sum.inl k) : CycV n × CycV n)) ?_)
      (by exact_mod_cast card_image_le)
    rintro (x | x) (y | y) ha hb hadj
    · simp at ha
    · simp at ha
    · rw [cycG_rl] at hadj
      subst hadj
      simp only [mem_image, Sum.inr.injEq, exists_eq_right] at ha
      exact mem_image.mpr ⟨y, ha, rfl⟩
    · exact absurd hadj (cycG_rr _ _)

/-- The arc `{i-1, i, i+1}` with its terminals costs at most 2. -/
theorem cyc_ub_win (i : ZMod n) : ∃ U : Finset (CycV n),
    (∀ v k, cycCol n v = some k → (v ∈ U ↔ k ∈ ({i - 1, i, i + 1} : Finset (ZMod n)))) ∧
      cut (cycG n) (fun _ => 1) U ≤ 2 := by
  refine ⟨({i - 1, i, i + 1} : Finset (ZMod n)).image Sum.inl ∪
    ({i - 1, i, i + 1} : Finset (ZMod n)).image Sum.inr, ?_, ?_⟩
  · rintro (x | x) k h
    · simp [cycCol] at h
    · simp only [cycCol, Option.some.injEq] at h
      subst h
      simp
  · refine le_trans (cut_unit_le (cycG n) _
      {((Sum.inl (i + 1), Sum.inl (i + 2)) : CycV n × CycV n), (Sum.inl (i - 1), Sum.inl (i - 2))}
      ?_) (by exact_mod_cast card_le_two)
    have hl : ∀ x : ZMod n, Sum.inl x ∈ ({i - 1, i, i + 1} : Finset (ZMod n)).image Sum.inl ∪
        ({i - 1, i, i + 1} : Finset (ZMod n)).image Sum.inr ↔ (x = i - 1 ∨ x = i ∨ x = i + 1) := by
      intro x; simp
    have hr : ∀ x : ZMod n, Sum.inr x ∈ ({i - 1, i, i + 1} : Finset (ZMod n)).image Sum.inl ∪
        ({i - 1, i, i + 1} : Finset (ZMod n)).image Sum.inr ↔ (x = i - 1 ∨ x = i ∨ x = i + 1) := by
      intro x; simp
    rintro (x | x) (y | y) ha hb hadj
    · rw [hl] at ha hb
      rw [cycG_ll] at hadj
      rw [mem_insert, mem_singleton]
      rcases ha with rfl | rfl | rfl <;> rcases hadj.2 with rfl | h
      · exact absurd (Or.inr (Or.inl (by ring))) hb
      · right
        have : y = i - 2 := by linear_combination -h
        rw [this]
      · exact absurd (Or.inr (Or.inr rfl)) hb
      · exact absurd (Or.inl (by linear_combination -h)) hb
      · left
        have : i + 1 + 1 = i + 2 := by ring
        rw [this]
      · exact absurd (Or.inr (Or.inl (by linear_combination -h))) hb
    · rw [hl] at ha
      rw [hr] at hb
      rw [cycG_lr] at hadj
      subst hadj
      exact absurd ha hb
    · rw [hr] at ha
      rw [hl] at hb
      rw [cycG_rl] at hadj
      subst hadj
      exact absurd ha hb
    · exact absurd hadj (cycG_rr _ _)

/-- **The cycle model satisfies the hypotheses of `no_tree_ring`** with `λ = 1`: its minimum
cut function `S` exists and takes the values (a)-(d). -/
theorem cycle_profile (hn : 7 ≤ n) : ∃ S : Finset (ZMod n) → ℝ,
    (∀ Q, IsLeast {x | ∃ U : Finset (CycV n),
      (∀ v k, cycCol n v = some k → (v ∈ U ↔ k ∈ Q)) ∧ x = cut (cycG n) (fun _ => 1) U} (S Q)) ∧
    (∀ i, S {i} = 1) ∧ (∀ i, S {i, i + 1} = 2 * 1) ∧
    (∀ i, S {i - 1, i, i + 1} = 2 * 1) ∧ (∀ t, S {t, t + 2, t + 3} = 3 * 1) := by
  classical
  -- minima exist because there are finitely many sides
  have hex : ∀ Q : Finset (ZMod n), ∃ x, IsLeast {x | ∃ U : Finset (CycV n),
      (∀ v k, cycCol n v = some k → (v ∈ U ↔ k ∈ Q)) ∧ x = cut (cycG n) (fun _ => 1) U} x := by
    intro Q
    obtain ⟨U0, hU0, -⟩ := cyc_ub_term Q
    obtain ⟨U, hU, hmin⟩ := exists_min_image
      ((univ : Finset (Finset (CycV n))).filter
        fun U => ∀ v k, cycCol n v = some k → (v ∈ U ↔ k ∈ Q))
      (cut (cycG n) (fun _ => 1)) ⟨U0, by simp only [mem_filter, mem_univ, true_and]; exact hU0⟩
    rw [mem_filter] at hU
    refine ⟨_, ⟨U, hU.2, rfl⟩, ?_⟩
    rintro x ⟨U', hU', rfl⟩
    exact hmin U' (by simp only [mem_filter, mem_univ, true_and]; exact hU')
  choose S hS using hex
  have hval : ∀ (Q : Finset (ZMod n)) (c : ℝ),
      (∃ U : Finset (CycV n), (∀ v k, cycCol n v = some k → (v ∈ U ↔ k ∈ Q)) ∧
        cut (cycG n) (fun _ => 1) U ≤ c) →
      (∀ U : Finset (CycV n), (∀ k : ZMod n, Sum.inr k ∈ U ↔ k ∈ Q) →
        c ≤ cut (cycG n) (fun _ => 1) U) → S Q = c := by
    rintro Q c ⟨U, hU, hc⟩ hlb
    apply le_antisymm
    · exact le_trans ((hS Q).2 ⟨U, hU, rfl⟩) hc
    · obtain ⟨U', hU', hx⟩ := (hS Q).1
      rw [hx]
      exact hlb U' fun k => hU' (Sum.inr k) k rfl
  have h1ne : (1 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 1 (by omega) (by omega)
  have h2ne : (2 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 2 (by omega) (by omega)
  have h3ne : (3 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 3 (by omega) (by omega)
  have h4ne : (4 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 4 (by omega) (by omega)
  refine ⟨S, hS, ?_, ?_, ?_, ?_⟩
  · intro i
    refine hval {i} 1 (by simpa using cyc_ub_term ({i} : Finset (ZMod n))) fun U hU => ?_
    have := cyc_lb_gen hn U {i} hU 1 (by simp) (by rw [card_singleton]; omega) (by omega)
    simpa using this
  · intro i
    have hne : i ≠ i + 1 := fun h => h1ne (by linear_combination -h)
    have hcard : ({i, i + 1} : Finset (ZMod n)).card = 2 := card_pair_eq_two_iff.mpr hne
    refine hval {i, i + 1} (2 * 1) ?_ fun U hU => ?_
    · obtain ⟨U, hU, hc⟩ := cyc_ub_term ({i, i + 1} : Finset (ZMod n))
      rw [hcard] at hc
      exact ⟨U, hU, by norm_num at hc ⊢; exact hc⟩
    · have := cyc_lb_gen hn U {i, i + 1} hU 2 (by omega) (by omega) (by omega)
      norm_num at this ⊢
      exact this
  · intro i
    have e1 : i - 1 ≠ i := fun h => h1ne (by linear_combination -h)
    have e2 : i - 1 ≠ i + 1 := fun h => h2ne (by linear_combination -h)
    have e3 : i ≠ i + 1 := fun h => h1ne (by linear_combination -h)
    have hcard : ({i - 1, i, i + 1} : Finset (ZMod n)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, e1, e2, e3, rfl⟩
    refine hval {i - 1, i, i + 1} (2 * 1) ?_ fun U hU => ?_
    · obtain ⟨U, hU, hc⟩ := cyc_ub_win i
      exact ⟨U, hU, by norm_num at hc ⊢; exact hc⟩
    · have := cyc_lb_gen hn U {i - 1, i, i + 1} hU 2 (by omega) (by omega) (by omega)
      norm_num at this ⊢
      exact this
  · intro t
    have e1 : t ≠ t + 2 := fun h => h2ne (by linear_combination -h)
    have e2 : t ≠ t + 3 := fun h => h3ne (by linear_combination -h)
    have e3 : t + 2 ≠ t + 3 := fun h => h1ne (by linear_combination -h)
    have hcard : ({t, t + 2, t + 3} : Finset (ZMod n)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, e1, e2, e3, rfl⟩
    refine hval {t, t + 2, t + 3} (3 * 1) ?_ fun U hU => ?_
    · obtain ⟨U, hU, hc⟩ := cyc_ub_term ({t, t + 2, t + 3} : Finset (ZMod n))
      rw [hcard] at hc
      exact ⟨U, hU, by norm_num at hc ⊢; exact hc⟩
    · rw [mul_one]
      by_cases h1 : ∃ x : ZMod n, Sum.inl x ∈ U
      · by_cases h2 : ∃ y : ZMod n, Sum.inl y ∉ U
        · by_cases h3 : ∃ x : ZMod n, ¬ (Sum.inl x ∈ U ↔ Sum.inr x ∈ U)
          · exact cyc_lb_three hn U h1 h2 h3
          · have hB : ∀ x : ZMod n, Sum.inl x ∈ U ↔ (x = t ∨ x = t + 2 ∨ x = t + 3) := by
              intro x
              have : Sum.inl x ∈ U ↔ Sum.inr x ∈ U := by
                by_contra h; exact h3 ⟨x, h⟩
              rw [this, hU]
              simp
            have a1 : t + 1 ≠ t := fun h => h1ne (by linear_combination h)
            have a2 : t + 1 ≠ t + 2 := fun h => h1ne (by linear_combination -h)
            have a3 : t + 1 ≠ t + 3 := fun h => h2ne (by linear_combination -h)
            have b1 : t + 3 + 1 ≠ t := fun h => h4ne (by linear_combination h)
            have b2 : t + 3 + 1 ≠ t + 2 := fun h => h2ne (by linear_combination h)
            have b3 : t + 3 + 1 ≠ t + 3 := fun h => h1ne (by linear_combination h)
            have := cut_unit_ge (cycG n) U
              {((Sum.inl t, Sum.inl (t + 1)) : CycV n × CycV n),
                (Sum.inl (t + 2), Sum.inl (t + 1)), (Sum.inl (t + 3), Sum.inl (t + 3 + 1))} (by
              intro e he
              simp only [mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact ⟨(hB _).mpr (Or.inl rfl), fun h => by
                  rcases (hB _).mp h with h | h | h
                  · exact a1 h
                  · exact a2 h
                  · exact a3 h, (cycG_ll _ _).mpr ⟨a1.symm, Or.inl rfl⟩⟩
              · exact ⟨(hB _).mpr (Or.inr (Or.inl rfl)), fun h => by
                  rcases (hB _).mp h with h | h | h
                  · exact a1 h
                  · exact a2 h
                  · exact a3 h, (cycG_ll _ _).mpr ⟨a2.symm, Or.inr (by ring)⟩⟩
              · exact ⟨(hB _).mpr (Or.inr (Or.inr rfl)), fun h => by
                  rcases (hB _).mp h with h | h | h
                  · exact b1 h
                  · exact b2 h
                  · exact b3 h, (cycG_ll _ _).mpr ⟨b3.symm, Or.inl rfl⟩⟩)
            rw [card_eq_three.mpr ⟨_, _, _,
              fun h => e1 (Sum.inl.inj (congrArg Prod.fst h)),
              fun h => e2 (Sum.inl.inj (congrArg Prod.fst h)),
              fun h => e3 (Sum.inl.inj (congrArg Prod.fst h)), rfl⟩] at this
            calc (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
              _ ≤ _ := this
        · have := cyc_lb_in U {t, t + 2, t + 3} hU fun x => by
            by_contra h; exact h2 ⟨x, h⟩
          rw [hcard] at this
          refine le_trans ?_ this
          have : 3 ≤ n - 3 := by omega
          exact_mod_cast this
      · have := cyc_lb_out U {t, t + 2, t + 3} hU fun x hx => h1 ⟨x, hx⟩
        rw [hcard] at this
        exact_mod_cast this

/-- The seven-label instance: the ring model of He-Hubeny-Rota entropy ray #207. -/
theorem cycle_profile_seven : ∃ S : Finset (ZMod 7) → ℝ,
    (∀ Q, IsLeast {x | ∃ U : Finset (CycV 7),
      (∀ v k, cycCol 7 v = some k → (v ∈ U ↔ k ∈ Q)) ∧ x = cut (cycG 7) (fun _ => 1) U} (S Q)) ∧
    (∀ i, S {i} = 1) ∧ (∀ i, S {i, i + 1} = 2 * 1) ∧
    (∀ i, S {i - 1, i, i + 1} = 2 * 1) ∧ (∀ t, S {t, t + 2, t + 3} = 3 * 1) :=
  cycle_profile (n := 7) (le_refl 7)

/-- Consistency check: the two results plug together, so the cycle model is not a tree. -/
theorem cycG_not_isTree (hn : 7 ≤ n) : ¬ (cycG n).IsTree := fun hG => by
  obtain ⟨S, hS, ha, hb, hc, hd⟩ := cycle_profile hn
  exact no_tree_ring n hn (cycG n) hG (fun _ => 1) (fun _ => zero_le_one) (cycCol n) 1 one_pos
    S hS ha hb hc hd

end RingObs
