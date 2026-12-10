module

public import RingObstruction.Cut
public import RingObstruction.Tree

/-!
# Window sides and the integer lift (steps 2-4)

`Mw i` is the least optimal side for the window `{i-1, i, i+1}`. Two windows whose centres are
at cyclic distance at least 3 have disjoint least sides, so every vertex has a doubled angle
`θ v` (an integer representative) within 2 of `2 i` for every window side `Mw i` containing it.
On a tree these lift to integers `L v` such that each window side splits, by the value of `L`,
into pieces with no edges between them.
-/

@[expose] public section

namespace RingObs

open Finset

theorem eq_of_cast_eq {n : ℕ} (hn : 7 ≤ n) {x y : ℤ} (h : (x : ZMod n) = (y : ZMod n))
    (h1 : y - x < 7) (h2 : -7 < y - x) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
  omega

open Classical in
/-- A representative of `x` modulo `N`, equal to `e` whenever `x ≡ e` with `|e| ≤ 4`. -/
noncomputable def nearRep (N x : ℤ) : ℤ :=
  if h : ∃ e : ℤ, -4 ≤ e ∧ e ≤ 4 ∧ N ∣ x - e then h.choose else x

theorem nearRep_dvd (N x : ℤ) : N ∣ x - nearRep N x := by
  unfold nearRep
  split_ifs with h
  · exact h.choose_spec.2.2
  · simp

theorem nearRep_eq {N x e : ℤ} (hN : 8 < N) (h1 : -4 ≤ e) (h2 : e ≤ 4) (h3 : N ∣ x - e) :
    nearRep N x = e := by
  have h : ∃ e : ℤ, -4 ≤ e ∧ e ≤ 4 ∧ N ∣ x - e := ⟨e, h1, h2, h3⟩
  unfold nearRep
  rw [dite_eq_left h]
  obtain ⟨g1, g2, g3⟩ := h.choose_spec
  have hd : N ∣ h.choose - e := by
    have := dvd_sub h3 g3
    rwa [show x - e - (x - h.choose) = h.choose - e by ring] at this
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
  (col : V → Option (ZMod n))

/-- The terminals: the coloured vertices. -/
def Term (col : V → Option (ZMod n)) : V → Prop := fun v => col v ≠ none

/-- The terminal pattern of the window `{i-1, i, i+1}`. -/
def Pw (col : V → Option (ZMod n)) (i : ZMod n) : V → Prop :=
  fun v => ∃ k, col v = some k ∧ ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ k = i + (e : ZMod n)

/-- The terminal pattern of the single label `k`. -/
def Ps (col : V → Option (ZMod n)) (k : ZMod n) : V → Prop := fun v => col v = some k

/-- Least optimal side of the window centred at `i`. -/
noncomputable def Mw (i : ZMod n) : Finset V := least G w hw (Term col) (Pw col i)

/-- Least optimal side of the single label `k`. -/
noncomputable def Ms (k : ZMod n) : Finset V := least G w hw (Term col) (Ps col k)

theorem Mw_inter {i j : ZMod n} {v : V} (hi : v ∈ Mw G w hw col i) (hj : v ∈ Mw G w hw col j) :
    ∃ d : ℤ, -2 ≤ d ∧ d ≤ 2 ∧ j = i + (d : ZMod n) := by
  by_contra hcon
  refine least_disjoint hw ?_ v hi hj
  rintro u - ⟨k, hk, e, he1, he2, rfl⟩ ⟨k', hk', e', he1', he2', hkk⟩
  rw [hk] at hk'
  obtain rfl := Option.some.inj hk'
  exact hcon ⟨e - e', by omega, by omega, by push_cast; linear_combination -hkk⟩

theorem theta_exists (hn : 7 ≤ n) (v : V) :
    ∃ θ : ℤ, ∀ i, v ∈ Mw G w hw col i →
      ∃ z : ℤ, (z : ZMod n) = i ∧ -2 ≤ θ - 2 * z ∧ θ - 2 * z ≤ 2 := by
  classical
  by_cases hJ : ∃ i0, v ∈ Mw G w hw col i0
  · obtain ⟨i0, h0⟩ := hJ
    obtain ⟨z0, rfl⟩ := ZMod.intCast_surjective i0
    obtain ⟨E, hmem⟩ : ∃ E : Finset ℤ, ∀ e, e ∈ E ↔
        (-2 ≤ e ∧ e ≤ 2) ∧ v ∈ Mw G w hw col ((z0 : ZMod n) + (e : ZMod n)) :=
      ⟨(Finset.Icc (-2 : ℤ) 2).filter
        (fun e : ℤ => v ∈ Mw G w hw col ((z0 : ZMod n) + (e : ZMod n))), fun e => by simp⟩
    have h0E : (0 : ℤ) ∈ E := (hmem 0).mpr ⟨by omega, by simpa using h0⟩
    have hne : E.Nonempty := ⟨0, h0E⟩
    obtain ⟨lo, hlo⟩ : ∃ lo, lo = E.min' hne := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ hi, hi = E.max' hne := ⟨_, rfl⟩
    have hloE : lo ∈ E := hlo ▸ E.min'_mem hne
    have hhiE : hi ∈ E := hhi ▸ E.max'_mem hne
    have blo := ((hmem lo).mp hloE).1
    have bhi := ((hmem hi).mp hhiE).1
    have hdiam : hi - lo ≤ 2 := by
      obtain ⟨d, d1, d2, hd⟩ :=
        Mw_inter G w hw col ((hmem lo).mp hloE).2 ((hmem hi).mp hhiE).2
      have hc : ((z0 + hi : ℤ) : ZMod n) = ((z0 + lo + d : ℤ) : ZMod n) := by
        push_cast; exact hd
      have := eq_of_cast_eq hn hc (by omega) (by omega)
      omega
    refine ⟨2 * z0 + lo + hi, fun i hi' => ?_⟩
    obtain ⟨d, d1, d2, hd⟩ := Mw_inter G w hw col h0 hi'
    have hdE : d ∈ E := (hmem d).mpr ⟨⟨d1, d2⟩, by rw [← hd]; exact hi'⟩
    have g1 : lo ≤ d := hlo ▸ E.min'_le d hdE
    have g2 : d ≤ hi := hhi ▸ E.le_max' d hdE
    exact ⟨z0 + d, by push_cast; exact hd.symm, by omega, by omega⟩
  · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hJ⟩

/-- The integer lift: every vertex of a window side `Mw i` sits within 2 of `2 m` for an
integer `m ≡ i`, and `m` is constant along the edges inside `Mw i`. -/
theorem structure_exists (hn : 7 ≤ n) (hG : G.IsTree) :
    ∃ L : V → ℤ,
      (∀ i v, v ∈ Mw G w hw col i →
        ∃ m : ℤ, (m : ZMod n) = i ∧ -2 ≤ L v - 2 * m ∧ L v - 2 * m ≤ 2) ∧
      (∀ i u v (m : ℤ), G.Adj u v → u ∈ Mw G w hw col i → v ∈ Mw G w hw col i →
        (m : ZMod n) = i → -2 ≤ L u - 2 * m → L u - 2 * m ≤ 2 →
        -2 ≤ L v - 2 * m ∧ L v - 2 * m ≤ 2) := by
  choose θ hθ using theta_exists G w hw col hn
  obtain ⟨L0, hL0⟩ := tree_potential hG (fun u v => nearRep (2 * n) (θ v - θ u))
  have hL0' : ∀ u v, G.Adj u v → L0 v - L0 u = nearRep (2 * n) (θ v - θ u) ∨
      L0 u - L0 v = nearRep (2 * n) (θ u - θ v) := hL0
  obtain ⟨r⟩ := hG.connected.nonempty
  have hLθ : ∀ v, ∃ t : ℤ, L0 v - (L0 r - θ r) - θ v = 2 * n * t := by
    refine conn_induct hG.connected _ r ⟨0, by ring⟩ ?_
    rintro u v huv ⟨t1, ht1⟩
    rcases hL0' u v huv with hc | hc
    · obtain ⟨t2, ht2⟩ := nearRep_dvd (2 * n) (θ v - θ u)
      exact ⟨t1 - t2, by linear_combination ht1 - ht2 + hc⟩
    · obtain ⟨t2, ht2⟩ := nearRep_dvd (2 * n) (θ u - θ v)
      exact ⟨t1 + t2, by linear_combination ht1 + ht2 - hc⟩
  obtain ⟨L, hL, hedge⟩ : ∃ L : V → ℤ, (∀ v, ∃ t : ℤ, L v - θ v = 2 * n * t) ∧
      (∀ u v, G.Adj u v → L v - L u = nearRep (2 * n) (θ v - θ u) ∨
        L u - L v = nearRep (2 * n) (θ u - θ v)) := by
    refine ⟨fun v => L0 v - (L0 r - θ r), fun v => hLθ v, fun u v huv => ?_⟩
    rcases hL0' u v huv with hc | hc
    · left
      show L0 v - (L0 r - θ r) - (L0 u - (L0 r - θ r)) = _
      rw [← hc]; ring
    · right
      show L0 u - (L0 r - θ r) - (L0 v - (L0 r - θ r)) = _
      rw [← hc]; ring
  have F1 : ∀ i v, v ∈ Mw G w hw col i →
      ∃ m : ℤ, (m : ZMod n) = i ∧ -2 ≤ L v - 2 * m ∧ L v - 2 * m ≤ 2 := by
    intro i v hv
    obtain ⟨z, hz, b1, b2⟩ := hθ v i hv
    obtain ⟨t, ht⟩ := hL v
    refine ⟨z + n * t, ?_, by linarith, by linarith⟩
    push_cast
    rw [hz, ZMod.natCast_self]
    ring
  refine ⟨L, F1, ?_⟩
  intro i u v m huv hu hv hm b1 b2
  obtain ⟨m', hm', c1, c2⟩ := F1 i v hv
  have hmm : (m : ZMod n) = (m' : ZMod n) := hm.trans hm'.symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmm
  obtain ⟨t, ht⟩ := hmm
  obtain ⟨tu, htu⟩ := hL u
  obtain ⟨tv, htv⟩ := hL v
  have hN : (8 : ℤ) < 2 * n := by omega
  rcases hedge u v huv with hc | hc
  · have := nearRep_eq hN (x := θ v - θ u) (e := (L v - 2 * m') - (L u - 2 * m))
      (by omega) (by omega) ⟨tu - tv + t, by linear_combination htu - htv + 2 * ht⟩
    rw [this] at hc
    have hmeq : m' = m := by omega
    subst hmeq
    exact ⟨c1, c2⟩
  · have := nearRep_eq hN (x := θ u - θ v) (e := (L u - 2 * m) - (L v - 2 * m'))
      (by omega) (by omega) ⟨tv - tu - t, by linear_combination htv - htu - 2 * ht⟩
    rw [this] at hc
    have hmeq : m' = m := by omega
    subst hmeq
    exact ⟨c1, c2⟩

end RingObs
