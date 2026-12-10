module

public import RingObstruction.Imports

/-!
# Cuts and minimum cuts (step 1 of the written proof)

`cut G w U` is the total weight of the edges with exactly one endpoint in `U`, written as a
sum over ordered pairs `(a, b)` with `a ∈ U`, `b ∉ U`, `a ~ b` (each such edge is counted once).
`mc G w T P` is the minimum cut over the sides `U` that agree with the pattern `P` on the
terminals `T`.
-/

@[expose] public section

namespace RingObs

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weight of the edges with exactly one endpoint in `U`. -/
def cut (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (U : Finset V) : ℝ :=
  ∑ a, ∑ b, if a ∈ U ∧ b ∉ U ∧ G.Adj a b then w s(a, b) else 0

variable (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)

theorem cut_nonneg (hw : ∀ e, 0 ≤ w e) (U : Finset V) : 0 ≤ cut G w U := by
  unfold cut
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  split_ifs
  · exact hw _
  · exact le_rfl

theorem cut_empty : cut G w ∅ = 0 := by
  simp [cut]

theorem cut_compl (U : Finset V) : cut G w Uᶜ = cut G w U := by
  unfold cut
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have h1 : s(b, a) = s(a, b) := Sym2.eq_swap
  have h2 : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> by_cases hab : G.Adj a b <;>
    simp [ha, hb, hab, h1, h2]

theorem cut_inter_union (hw : ∀ e, 0 ≤ w e) (U U' : Finset V) :
    cut G w (U ∩ U') + cut G w (U ∪ U') ≤ cut G w U + cut G w U' := by
  unfold cut
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have := hw s(a, b)
  by_cases hab : G.Adj a b <;> by_cases h1 : a ∈ U <;> by_cases h2 : a ∈ U' <;>
    by_cases h3 : b ∈ U <;> by_cases h4 : b ∈ U' <;> simp [hab, h1, h2, h3, h4] <;> linarith

theorem cut_sdiff (hw : ∀ e, 0 ≤ w e) (U U' : Finset V) :
    cut G w (U \ U') + cut G w (U' \ U) ≤ cut G w U + cut G w U' := by
  have h := cut_inter_union G w hw U U'ᶜ
  rw [cut_compl] at h
  have e1 : U ∩ U'ᶜ = U \ U' := by
    ext v; simp
  have e2 : U ∪ U'ᶜ = (U' \ U)ᶜ := by
    ext v; simp only [mem_union, mem_compl, mem_sdiff]; tauto
  rw [e1, e2, cut_compl] at h
  exact h

theorem sum_ite_le_of_unique {ι : Type*} (F : Finset ι) (p : ι → Prop) [DecidablePred p] (t : ℝ)
    (ht : 0 ≤ t) (hdis : ∀ m ∈ F, ∀ m' ∈ F, p m → p m' → m = m') :
    ∑ m ∈ F, (if p m then t else 0) ≤ t := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : (F.filter p).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    rw [mem_filter] at hx hy
    exact hdis x hx.1 y hy.1 hx.2 hy.2
  have hc' : (((F.filter p).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hc
  calc ((F.filter p).card : ℝ) * t ≤ 1 * t := mul_le_mul_of_nonneg_right hc' ht
    _ = t := one_mul t

/-- If `M` is split into pieces `{v ∈ M | R v m}` with no edge of `M` joining two different
pieces, the costs of the pieces add up to at most the cost of `M`. -/
theorem cut_fibers (hw : ∀ e, 0 ≤ w e) {ι : Type*} (M : Finset V) (R : V → ι → Prop)
    [∀ m, DecidablePred fun v => R v m] (F : Finset ι)
    (hadj : ∀ a b m, a ∈ M → b ∈ M → G.Adj a b → m ∈ F → R a m → R b m)
    (hdis : ∀ a m m', m ∈ F → m' ∈ F → R a m → R a m' → m = m') :
    ∑ m ∈ F, cut G w (M.filter fun v => R v m) ≤ cut G w M := by
  classical
  have h1 : ∀ m ∈ F, cut G w (M.filter fun v => R v m) =
      ∑ a, ∑ b, if R a m then (if a ∈ M ∧ b ∉ M ∧ G.Adj a b then w s(a, b) else 0) else 0 := by
    intro m hm
    unfold cut
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hR : R a m
    · by_cases ha : a ∈ M
      · by_cases hab : G.Adj a b
        · by_cases hb : b ∈ M
          · have := hadj a b m ha hb hab hm hR
            simp [hR, ha, hab, hb, this]
          · simp [hR, ha, hab, hb]
        · simp [hab]
      · simp [ha]
    · simp [hR]
  rw [sum_congr rfl h1, sum_comm]
  unfold cut
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  refine sum_ite_le_of_unique F (fun m => R a m) _ ?_ fun m hm m' hm' h h' => hdis a m m' hm hm' h h'
  split_ifs
  · exact hw _
  · exact le_rfl

/-! ### Minimum cuts with a prescribed pattern on the terminals -/

/-- `U` agrees with the pattern `P` on the terminals `T`. -/
def Adm (T P : V → Prop) (U : Finset V) : Prop := ∀ v, T v → (v ∈ U ↔ P v)

theorem exists_opt (T P : V → Prop) :
    ∃ U : Finset V, Adm T P U ∧ ∀ U', Adm T P U' → cut G w U ≤ cut G w U' := by
  classical
  have hne : ((univ : Finset (Finset V)).filter (Adm T P)).Nonempty :=
    ⟨univ.filter P, by simp [Adm]⟩
  obtain ⟨U, hU, hmin⟩ := exists_min_image _ (cut G w) hne
  rw [mem_filter] at hU
  exact ⟨U, hU.2, fun U' hU' => hmin U' (by simp [hU'])⟩

/-- The minimum cut over sides agreeing with `P` on the terminals `T`. -/
noncomputable def mc (T P : V → Prop) : ℝ := cut G w (exists_opt G w T P).choose

variable {G w}
variable {T P P' : V → Prop}

theorem mc_le {U : Finset V} (h : Adm T P U) : mc G w T P ≤ cut G w U :=
  (exists_opt G w T P).choose_spec.2 U h

variable (G w T P) in
theorem mc_attained : ∃ U : Finset V, Adm T P U ∧ cut G w U = mc G w T P :=
  ⟨_, (exists_opt G w T P).choose_spec.1, rfl⟩

variable (G w T P) in
theorem mc_isLeast : IsLeast {x | ∃ U : Finset V, Adm T P U ∧ x = cut G w U} (mc G w T P) := by
  obtain ⟨U, hU, hc⟩ := mc_attained G w T P
  refine ⟨⟨U, hU, hc.symm⟩, ?_⟩
  rintro x ⟨U', hU', rfl⟩
  exact mc_le hU'

theorem mc_congr (h : ∀ v, T v → (P v ↔ P' v)) : mc G w T P = mc G w T P' := by
  apply le_antisymm
  · obtain ⟨U, hU, hc⟩ := mc_attained G w T P'
    rw [← hc]
    exact mc_le fun v hv => (hU v hv).trans (h v hv).symm
  · obtain ⟨U, hU, hc⟩ := mc_attained G w T P
    rw [← hc]
    exact mc_le fun v hv => (hU v hv).trans (h v hv)

variable (T P) in
theorem mc_nonneg (hw : ∀ e, 0 ≤ w e) : 0 ≤ mc G w T P := by
  obtain ⟨U, _, hc⟩ := mc_attained G w T P
  rw [← hc]
  exact cut_nonneg G w hw U

variable (G w T) in
theorem mc_false (hw : ∀ e, 0 ≤ w e) : mc G w T (fun _ => False) = 0 := by
  apply le_antisymm
  · rw [← cut_empty G w]
    exact mc_le fun v _ => by simp
  · exact mc_nonneg T _ hw

variable (G w T P) in
theorem mc_compl : mc G w T (fun v => ¬ P v) = mc G w T P := by
  have key : ∀ P : V → Prop, mc G w T (fun v => ¬ P v) ≤ mc G w T P := by
    intro P
    obtain ⟨U, hU, hc⟩ := mc_attained G w T P
    rw [← hc, ← cut_compl]
    exact mc_le fun v hv => by rw [mem_compl, hU v hv]
  apply le_antisymm (key P)
  have := key (fun v => ¬ P v)
  rwa [mc_congr (P := fun v => ¬ ¬ P v) (P' := P) fun v _ => not_not] at this

variable (G w T P P') in
theorem mc_submod (hw : ∀ e, 0 ≤ w e) :
    mc G w T (fun v => P v ∧ P' v) + mc G w T (fun v => P v ∨ P' v)
      ≤ mc G w T P + mc G w T P' := by
  obtain ⟨U, hU, hc⟩ := mc_attained G w T P
  obtain ⟨U', hU', hc'⟩ := mc_attained G w T P'
  have h1 : mc G w T (fun v => P v ∧ P' v) ≤ cut G w (U ∩ U') :=
    mc_le fun v hv => by rw [mem_inter, hU v hv, hU' v hv]
  have h2 : mc G w T (fun v => P v ∨ P' v) ≤ cut G w (U ∪ U') :=
    mc_le fun v hv => by rw [mem_union, hU v hv, hU' v hv]
  linarith [cut_inter_union G w hw U U']

variable (G w T P P') in
theorem mc_posimod (hw : ∀ e, 0 ≤ w e) :
    mc G w T (fun v => P v ∧ ¬ P' v) + mc G w T (fun v => P' v ∧ ¬ P v)
      ≤ mc G w T P + mc G w T P' := by
  obtain ⟨U, hU, hc⟩ := mc_attained G w T P
  obtain ⟨U', hU', hc'⟩ := mc_attained G w T P'
  have h1 : mc G w T (fun v => P v ∧ ¬ P' v) ≤ cut G w (U \ U') :=
    mc_le fun v hv => by rw [mem_sdiff, hU v hv, hU' v hv]
  have h2 : mc G w T (fun v => P' v ∧ ¬ P v) ≤ cut G w (U' \ U) :=
    mc_le fun v hv => by rw [mem_sdiff, hU v hv, hU' v hv]
  linarith [cut_sdiff G w hw U U']

/-! ### Least optimal sides (step 2 of the written proof) -/

variable (G w T P) in
theorem exists_least (hw : ∀ e, 0 ≤ w e) :
    ∃ M : Finset V, Adm T P M ∧ cut G w M = mc G w T P ∧
      ∀ U, Adm T P U → cut G w U = mc G w T P → M ⊆ U := by
  classical
  obtain ⟨U0, hU0, hc0⟩ := mc_attained G w T P
  have hne : ((univ : Finset (Finset V)).filter
      (fun U => Adm T P U ∧ cut G w U = mc G w T P)).Nonempty := ⟨U0, by simp [hU0, hc0]⟩
  obtain ⟨M, hM, hmin⟩ := exists_min_image _ Finset.card hne
  rw [mem_filter] at hM
  obtain ⟨-, hMa, hMc⟩ := hM
  refine ⟨M, hMa, hMc, fun U hU hUc => ?_⟩
  have ha1 : Adm T P (M ∩ U) := fun v hv => by
    rw [mem_inter, hMa v hv, hU v hv, and_self]
  have ha2 : Adm T P (M ∪ U) := fun v hv => by
    rw [mem_union, hMa v hv, hU v hv, or_self]
  have h1 := mc_le (G := G) (w := w) ha1
  have h2 := mc_le (G := G) (w := w) ha2
  have h3 := cut_inter_union G w hw M U
  have hc : cut G w (M ∩ U) = mc G w T P := by linarith
  have hcard := hmin (M ∩ U) (by simp [ha1, hc])
  have := eq_of_subset_of_card_le (inter_subset_left : M ∩ U ⊆ M) hcard
  rw [← this]
  exact inter_subset_right

/-- The inclusion-least optimal side for the pattern `P`. -/
noncomputable def least (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (T P : V → Prop) : Finset V :=
  (exists_least G w T P hw).choose

variable (hw : ∀ e, 0 ≤ w e)

variable (T P) in
theorem least_adm : Adm T P (least G w hw T P) := (exists_least G w T P hw).choose_spec.1

variable (T P) in
theorem least_cut : cut G w (least G w hw T P) = mc G w T P :=
  (exists_least G w T P hw).choose_spec.2.1

theorem least_sub {U : Finset V} (hU : Adm T P U) (hc : cut G w U = mc G w T P) :
    least G w hw T P ⊆ U :=
  (exists_least G w T P hw).choose_spec.2.2 U hU hc

theorem least_mono (h : ∀ v, T v → P v → P' v) : least G w hw T P ⊆ least G w hw T P' := by
  have ha := least_adm (G := G) T P hw
  have ha' := least_adm (G := G) T P' hw
  have ha1 : Adm T P (least G w hw T P ∩ least G w hw T P') := fun v hv => by
    rw [mem_inter, ha v hv, ha' v hv]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', h v hv h'⟩⟩
  have ha2 : Adm T P' (least G w hw T P ∪ least G w hw T P') := fun v hv => by
    rw [mem_union, ha v hv, ha' v hv]
    exact ⟨fun h' => h'.elim (h v hv) id, Or.inr⟩
  have h1 := mc_le (G := G) (w := w) ha1
  have h2 := mc_le (G := G) (w := w) ha2
  have h3 := cut_inter_union G w hw (least G w hw T P) (least G w hw T P')
  have h4 := least_cut (G := G) T P hw
  have h5 := least_cut (G := G) T P' hw
  have := least_sub hw ha1 (by linarith)
  exact fun v hv => (mem_inter.mp (this hv)).2

theorem least_disjoint (h : ∀ v, T v → P v → P' v → False) (v : V)
    (hv : v ∈ least G w hw T P) (hv' : v ∈ least G w hw T P') : False := by
  have ha := least_adm (G := G) T P hw
  have ha' := least_adm (G := G) T P' hw
  have ha1 : Adm T P (least G w hw T P \ least G w hw T P') := fun v hv => by
    rw [mem_sdiff, ha v hv, ha' v hv]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', fun h'' => h v hv h' h''⟩⟩
  have ha2 : Adm T P' (least G w hw T P' \ least G w hw T P) := fun v hv => by
    rw [mem_sdiff, ha v hv, ha' v hv]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', fun h'' => h v hv h'' h'⟩⟩
  have h1 := mc_le (G := G) (w := w) ha1
  have h2 := mc_le (G := G) (w := w) ha2
  have h3 := cut_sdiff G w hw (least G w hw T P) (least G w hw T P')
  have h4 := least_cut (G := G) T P hw
  have h5 := least_cut (G := G) T P' hw
  have := least_sub hw ha1 (by linarith)
  exact (mem_sdiff.mp (this hv)).2 hv'

end RingObs
