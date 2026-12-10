module

public import RingObstruction.Structure
public import RingObstruction.Abstract

/-!
# No tree realizes the ring profile (step 5 and assembly)
-/

@[expose] public section

namespace RingObs

open Finset

theorem natCast_ne_zero_of_lt {n : ℕ} (c : ℕ) (h0 : 0 < c) (hc : c < n) : (c : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd h0 h
  omega

/-- **Main theorem.** For `n ≥ 7` no finite weighted tree with a partial colouring by `ZMod n`
has the ring profile of minimum cuts: `λ` on single labels, `2λ` on adjacent pairs, `2λ` on
windows of three consecutive labels and `3λ` on the triples `{t, t+2, t+3}`. -/
theorem no_tree_ring (n : ℕ) (hn : 7 ≤ n) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (col : V → Option (ZMod n)) (lam : ℝ) (hlam : 0 < lam)
    (S : Finset (ZMod n) → ℝ)
    (hS : ∀ Q, IsLeast {x | ∃ U : Finset V,
      (∀ v k, col v = some k → (v ∈ U ↔ k ∈ Q)) ∧ x = cut G w U} (S Q))
    (ha : ∀ i, S {i} = lam) (hb : ∀ i, S {i, i + 1} = 2 * lam)
    (hc : ∀ i, S {i - 1, i, i + 1} = 2 * lam) (hd : ∀ t, S {t, t + 2, t + 3} = 3 * lam) :
    False := by
  have : NeZero n := ⟨by omega⟩
  -- `S Q` is the minimum cut for the pattern "colour in `Q`"
  have hSmc : ∀ Q : Finset (ZMod n),
      S Q = mc G w (Term col) (fun v => ∃ k, col v = some k ∧ k ∈ Q) := by
    intro Q
    have hadm : ∀ U : Finset V, Adm (Term col) (fun v => ∃ k, col v = some k ∧ k ∈ Q) U ↔
        ∀ v k, col v = some k → (v ∈ U ↔ k ∈ Q) := by
      intro U
      constructor
      · intro h v k hk
        rw [h v (by simp [Term, hk])]
        constructor
        · rintro ⟨k', hk', hq⟩
          rw [hk] at hk'
          rw [Option.some.inj hk']
          exact hq
        · intro hq
          exact ⟨k, hk, hq⟩
      · intro h v hv
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hv
        rw [h v k hk]
        constructor
        · intro hq
          exact ⟨k, hk, hq⟩
        · rintro ⟨k', hk', hq⟩
          rw [hk] at hk'
          rw [Option.some.inj hk']
          exact hq
    apply le_antisymm
    · obtain ⟨U, hU, hcU⟩ :=
        mc_attained G w (Term col) (fun v => ∃ k, col v = some k ∧ k ∈ Q)
      rw [← hcU]
      exact (hS Q).2 ⟨U, (hadm U).mp hU, rfl⟩
    · obtain ⟨U, hU, hx⟩ := (hS Q).1
      rw [hx]
      exact mc_le ((hadm U).mpr hU)
  obtain ⟨L, F1, F2⟩ := structure_exists G w hw col hn hG
  have hMw : ∀ i, cut G w (Mw G w hw col i) = 2 * lam := by
    intro i
    rw [Mw, least_cut, ← hc i, hSmc]
    refine mc_congr fun v _ => ?_
    constructor
    · rintro ⟨k, hk, e, e1, e2, rfl⟩
      refine ⟨_, hk, ?_⟩
      have : e = -1 ∨ e = 0 ∨ e = 1 := by omega
      rcases this with rfl | rfl | rfl <;> simp [sub_eq_add_neg]
    · rintro ⟨k, hk, hq⟩
      simp only [mem_insert, mem_singleton] at hq
      refine ⟨k, hk, ?_⟩
      rcases hq with rfl | rfl | rfl
      · exact ⟨-1, by omega, by omega, by push_cast; ring⟩
      · exact ⟨0, by omega, by omega, by simp⟩
      · exact ⟨1, by omega, by omega, by simp⟩
  have hMs : ∀ k, cut G w (Ms G w hw col k) = lam := by
    intro k
    rw [Ms, least_cut, ← ha k, hSmc]
    refine mc_congr fun v _ => ?_
    simp [Ps]
  -- a vertex in the two outer windows of `k` sits exactly at an even lift `2 p`, `p ≡ k`
  have F3 : ∀ k v, v ∈ Mw G w hw col (k - 1) → v ∈ Mw G w hw col (k + 1) →
      ∃ p : ℤ, (p : ZMod n) = k ∧ L v = 2 * p := by
    intro k v h1 h2
    obtain ⟨m1, e1, a1, a2⟩ := F1 _ v h1
    obtain ⟨m2, e2, b1, b2⟩ := F1 _ v h2
    have hc' : ((m1 + 2 : ℤ) : ZMod n) = ((m2 : ℤ) : ZMod n) := by
      push_cast; rw [e1, e2]; ring
    have := eq_of_cast_eq hn hc' (by omega) (by omega)
    exact ⟨m1 + 1, by push_cast; rw [e1]; ring, by omega⟩
  obtain ⟨pos, hposdef⟩ : ∃ pos : V → ℤ, ∀ v, pos v = L v / 2 := ⟨fun v => L v / 2, fun _ => rfl⟩
  have hterm : ∀ v k, col v = some k → L v = 2 * pos v ∧ (pos v : ZMod n) = k := by
    intro v k hk
    have hT : Term col v := by simp [Term, hk]
    have h1 : v ∈ Mw G w hw col (k - 1) :=
      (least_adm (G := G) (w := w) (Term col) (Pw col (k - 1)) hw v hT).mpr
        ⟨k, hk, 1, by omega, by omega, by push_cast; ring⟩
    have h2 : v ∈ Mw G w hw col (k + 1) :=
      (least_adm (G := G) (w := w) (Term col) (Pw col (k + 1)) hw v hT).mpr
        ⟨k, hk, -1, by omega, by omega, by push_cast; ring⟩
    obtain ⟨p, hp, hLp⟩ := F3 k v h1 h2
    have : pos v = p := by rw [hposdef]; omega
    rw [this]
    exact ⟨hLp, hp⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ v, -B ≤ pos v ∧ pos v ≤ B := by
    refine ⟨∑ v, |pos v|, fun v => ?_⟩
    have := single_le_sum (f := fun v => |pos v|) (fun v _ => abs_nonneg (pos v)) (mem_univ v)
    exact abs_le.mp this
  -- the lifted cut function
  obtain ⟨s, hs⟩ : ∃ s : Set ℤ → ℝ, ∀ F, s F = mc G w (Term col) (fun v => pos v ∈ F) :=
    ⟨_, fun _ => rfl⟩
  have hsub : ∀ X Y, s (X ∩ Y) + s (X ∪ Y) ≤ s X + s Y := by
    intro X Y
    rw [hs, hs, hs, hs]
    exact mc_submod G w (Term col) (fun v => pos v ∈ X) (fun v => pos v ∈ Y) hw
  have hsymm : ∀ X, s Xᶜ = s X := by
    intro X
    rw [hs, hs]
    exact mc_compl G w (Term col) (fun v => pos v ∈ X)
  have hempty : s ∅ = 0 := by
    rw [hs]
    exact mc_false G w (Term col) hw
  have hnn : ∀ X, 0 ≤ s X := by
    intro X
    rw [hs]
    exact mc_nonneg _ _ hw
  have hloc : ∀ X Y : Set ℤ, (∀ m, -B ≤ m → m ≤ B → (m ∈ X ↔ m ∈ Y)) → s X = s Y := by
    intro X Y h
    rw [hs, hs]
    exact mc_congr fun v _ => h (pos v) (hB v).1 (hB v).2
  -- (1): windows centred at positions of one residue cost at most `S (W_i) = 2λ`
  have hW : ∀ (i : ZMod n) (F : Finset ℤ), (∀ m ∈ F, (m : ZMod n) = i) →
      ∑ m ∈ F, s (Set.Icc (m - 1) (m + 1)) ≤ 2 * lam := by
    intro i F hF
    rw [← hMw i]
    refine le_trans (sum_le_sum fun m hm => ?_)
      (cut_fibers G w hw (Mw G w hw col i)
        (fun v (m : ℤ) => -2 ≤ L v - 2 * m ∧ L v - 2 * m ≤ 2) F ?_ ?_)
    · rw [hs]
      refine mc_le fun v hv => ?_
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hv
      obtain ⟨hL2, hpk⟩ := hterm v k hk
      rw [mem_filter, Set.mem_Icc]
      constructor
      · rintro ⟨-, h1, h2⟩
        constructor <;> omega
      · rintro ⟨h1, h2⟩
        refine ⟨(least_adm (G := G) (w := w) (Term col) (Pw col i) hw v hv).mpr
          ⟨k, hk, pos v - m, by omega, by omega, ?_⟩, by omega, by omega⟩
        push_cast
        rw [hpk, hF m hm]
        ring
    · intro a b m ha' hb' hab hm h
      exact F2 i a b m hab ha' hb' (hF m hm) h.1 h.2
    · intro a m m' hm hm' h h'
      have h1 : -2 ≤ L a - 2 * m ∧ L a - 2 * m ≤ 2 := h
      have h2 : -2 ≤ L a - 2 * m' ∧ L a - 2 * m' ≤ 2 := h'
      exact eq_of_cast_eq hn ((hF m hm).trans (hF m' hm').symm) (by omega) (by omega)
  -- (2), upper bound: singletons at positions of one residue cost at most `S {k} = λ`
  have hDle : ∀ (k : ZMod n) (F : Finset ℤ), (∀ m ∈ F, (m : ZMod n) = k) →
      ∑ m ∈ F, s {m} ≤ lam := by
    intro k F hF
    rw [← hMs k]
    have hsubW : ∀ j : ZMod n, (∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ k = j + (e : ZMod n)) →
        Ms G w hw col k ⊆ Mw G w hw col j := by
      rintro j ⟨e, e1, e2, he⟩
      exact least_mono hw fun v _ hv => ⟨k, hv, e, e1, e2, he⟩
    have hk0 := hsubW k ⟨0, by omega, by omega, by simp⟩
    have hkm := hsubW (k - 1) ⟨1, by omega, by omega, by push_cast; ring⟩
    have hkp := hsubW (k + 1) ⟨-1, by omega, by omega, by push_cast; ring⟩
    refine le_trans (sum_le_sum fun m hm => ?_)
      (cut_fibers G w hw (Ms G w hw col k) (fun v (m : ℤ) => L v = 2 * m) F ?_ ?_)
    · rw [hs]
      refine mc_le fun v hv => ?_
      obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp hv
      obtain ⟨hL2, hpk⟩ := hterm v k' hk'
      rw [mem_filter, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h1⟩
        omega
      · intro h1
        have hkk : k' = k := by rw [← hpk, h1, hF m hm]
        rw [hkk] at hk'
        exact ⟨(least_adm (G := G) (w := w) (Term col) (Ps col k) hw v hv).mpr hk', by omega⟩
    · intro a b m ha' hb' hab hm h
      have h1 : L a = 2 * m := h
      have h2 := F2 k a b m hab (hk0 ha') (hk0 hb') (hF m hm) (by omega) (by omega)
      obtain ⟨p, hp, hLp⟩ := F3 k b (hkm hb') (hkp hb')
      have := eq_of_cast_eq hn (hp.trans (hF m hm).symm) (by omega) (by omega)
      show L b = 2 * m
      omega
    · intro a m m' hm hm' h h'
      have h1 : L a = 2 * m := h
      have h2 : L a = 2 * m' := h'
      omega
  -- (2), lower bound, by subadditivity
  have hDge : ∀ k : ZMod n,
      lam ≤ ∑ m ∈ (Icc (-B) B).filter (fun m : ℤ => (m : ZMod n) = k), s {m} := by
    intro k
    refine le_trans (le_of_eq ?_) (finset_subadd s hsub hnn hempty _)
    rw [← ha k, hSmc, hs]
    refine mc_congr fun v hv => ?_
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp hv
    obtain ⟨hL2, hpk⟩ := hterm v k' hk'
    simp only [mem_coe, mem_filter, mem_Icc, mem_singleton, hpk]
    constructor
    · rintro ⟨k'', h1, h2⟩
      rw [hk'] at h1
      exact ⟨hB v, (Option.some.inj h1).trans h2⟩
    · rintro ⟨-, h2⟩
      exact ⟨k', hk', h2⟩
  -- (3): additivity on sets of positions whose residues lie in an additive label set
  have hadd : ∀ (Q : Finset (ZMod n)), S Q = Q.card * lam → ∀ F : Finset ℤ,
      (∀ m ∈ F, (m : ZMod n) ∈ Q) → s ↑F = ∑ m ∈ F, s {m} := by
    intro Q hQ F hF
    obtain ⟨F', hF'⟩ : ∃ F' : Finset ℤ,
        F' = ((Icc (-B) B).filter (fun m : ℤ => (m : ZMod n) ∈ Q)) \ F := ⟨_, rfl⟩
    have hdisj : Disjoint F F' := by
      rw [hF']
      exact disjoint_sdiff
    have hres : ∀ m ∈ F ∪ F', (m : ZMod n) ∈ Q := by
      intro m hm
      rw [mem_union] at hm
      rcases hm with h | h
      · exact hF m h
      · rw [hF', mem_sdiff, mem_filter] at h
        exact h.1.2
    have h1 : S Q = s (↑F ∪ ↑F') := by
      rw [hSmc, hs]
      refine mc_congr fun v hv => ?_
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hv
      obtain ⟨hL2, hpk⟩ := hterm v k hk
      rw [← coe_union, mem_coe]
      constructor
      · rintro ⟨k', h1, h2⟩
        rw [hk] at h1
        rw [← Option.some.inj h1] at h2
        by_cases hin : pos v ∈ F
        · exact mem_union_left _ hin
        · refine mem_union_right _ ?_
          rw [hF', mem_sdiff, mem_filter, mem_Icc, hpk]
          exact ⟨⟨hB v, h2⟩, hin⟩
      · intro h
        refine ⟨k, hk, ?_⟩
        rw [← hpk]
        exact hres _ h
    have h2 := subadd s hsub hnn (↑F) (↑F')
    have h3 := finset_subadd s hsub hnn hempty F'
    have h4 := finset_subadd s hsub hnn hempty F
    have h5 : ∑ m ∈ F, s {m} + ∑ m ∈ F', s {m} ≤ Q.card * lam := by
      rw [← sum_union hdisj, ← sum_fiberwise_of_maps_to hres]
      calc _ ≤ ∑ _q ∈ Q, lam := sum_le_sum fun q _ => hDle q _ fun m hm => (mem_filter.mp hm).2
        _ = Q.card * lam := by rw [sum_const, nsmul_eq_mul]
    linarith
  have h1ne : (1 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 1 (by omega) (by omega)
  have h2ne : (2 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 2 (by omega) (by omega)
  have h3ne : (3 : ZMod n) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (n := n) 3 (by omega) (by omega)
  have hpair : ∀ m : ℤ, s (Set.Icc m (m + 1)) = s {m} + s {m + 1} := by
    intro m
    have hne : (m : ZMod n) ≠ (m : ZMod n) + 1 := fun h => h1ne (by linear_combination -h)
    have := hadd {(m : ZMod n), (m : ZMod n) + 1}
      (by rw [hb, card_pair_eq_two_iff.mpr hne]; norm_num) {m, m + 1} (by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp)
    rw [sum_pair (by omega)] at this
    rw [← this]
    congr 1
    ext x
    simp only [Set.mem_Icc, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  have htrip : ∀ m : ℤ, s {m, m + 2, m + 3} = s {m} + s {m + 2} + s {m + 3} := by
    intro m
    have e1 : (m : ZMod n) ≠ (m : ZMod n) + 2 := fun h => h2ne (by linear_combination -h)
    have e2 : (m : ZMod n) ≠ (m : ZMod n) + 3 := fun h => h3ne (by linear_combination -h)
    have e3 : (m : ZMod n) + 2 ≠ (m : ZMod n) + 3 := fun h => h1ne (by linear_combination -h)
    have := hadd {(m : ZMod n), (m : ZMod n) + 2, (m : ZMod n) + 3}
      (by rw [hd, card_eq_three.mpr ⟨_, _, _, e1, e2, e3, rfl⟩]; norm_num) {m, m + 2, m + 3} (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp)
    rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega), sum_pair (by omega),
      ← add_assoc] at this
    rw [← this]
    congr 1
    simp
  have hDtot : (n : ℝ) * lam ≤ ∑ m ∈ Icc (-B) B, s {m} := by
    rw [← sum_fiberwise (Icc (-B) B) (fun m : ℤ => (m : ZMod n)) (fun m => s {m})]
    calc (n : ℝ) * lam = ∑ _k : ZMod n, lam := by
          rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun k _ => hDge k
  have hwin : ∀ A B' : ℤ, ∑ m ∈ Icc A B', s (Set.Icc (m - 1) (m + 1))
      ≤ 2 * ∑ m ∈ Icc (-B) B, s {m} := by
    intro A B'
    rw [← sum_fiberwise (Icc A B') (fun m : ℤ => (m : ZMod n))
      (fun m => s (Set.Icc (m - 1) (m + 1)))]
    calc _ ≤ ∑ _i : ZMod n, 2 * lam :=
          sum_le_sum fun i _ => hW i _ fun m hm => (mem_filter.mp hm).2
      _ = (n : ℝ) * (2 * lam) := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ _ := by linarith
  have hpos : 0 < ∑ m ∈ Icc (-B) B, s {m} :=
    lt_of_lt_of_le (mul_pos (by exact_mod_cast (by omega : 0 < n)) hlam) hDtot
  exact abstract_contra s hsub hnn hempty (-B) B hsymm hloc hpair htrip hwin hpos

end RingObs
