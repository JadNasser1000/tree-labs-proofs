module

public import Ray111.MultiX

/-!
# The main theorem: ray #111 has no finite weighted-tree realization

The seven-label descent.  A piece `(F, c)` satisfying `Phi` (it realizes a positive multiple of
the five-party ray after merging `A, B`, and `A`, `B` are decoupled from each other and from the
heavy singletons, pairs and exceptional triples) is reduced, by induction on the number of edges,
to a normal form; in normal form the outermost-X argument gives a contradiction.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Ray111

open Finset Label

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Boolean edge inequalities -/

theorem xr_or_and : ∀ a b a' b' : Bool,
    xr (a || b) (a' || b') + xr (a && b) (a' && b') ≤ xr a a' + xr b b' := by decide

theorem xr_diff_diff : ∀ a b a' b' : Bool,
    xr (a && !b) (a' && !b') + xr (b && !a) (b' && !a') ≤ xr a a' + xr b b' := by decide

theorem xr_or_le : ∀ a b a' b' : Bool, xr (a || b) (a' || b') ≤ xr a a' + xr b b' := by decide

theorem beta_gen : ∀ sx sy nx ny ix iy dx dy : Bool, dx = dy →
    (dx = true → nx = false → ix = true ∧ sx = false) →
    (dy = true → ny = false → iy = true ∧ sy = false) →
    ¬ (nx = false ∧ ny = false) → (nx = true → ix = false) → (ny = true → iy = false) →
    xr (sx || (dx && nx)) (sy || (dy && ny)) +
        xr (ix || (dx && nx && !sx)) (iy || (dy && ny && !sy)) ≤
      xr sx sy + xr ix iy := by
  intro sx sy nx ny ix iy dx dy
  cases sx <;> cases sy <;> cases nx <;> cases ny <;> cases ix <;> cases iy <;> cases dx <;>
    cases dy <;> decide

theorem beta_special : ∀ sr nr ir : Bool, (nr = false → ir = true ∧ sr = false) →
    (nr = true → ir = false) →
    xr (true || (false && true)) (sr || (true && nr)) +
        xr (false || (false && true && !true)) (ir || (true && nr && !sr)) ≤
      xr true sr + xr false ir := by decide

/-! ### The seven-label hypotheses -/

/-- The hypotheses of the seven-label descent. -/
structure Phi (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) (c : V → Option Label) (k : ℝ) : Prop where
  forest : Forest F
  nonneg : ∀ e ∈ F, 0 ≤ w e
  ray : RayK F w c k
  ab : minCut F w c {A} + minCut F w c {B} ≤ minCut F w c {A, B}
  ya : ∀ m < 32, rayN m ≤ rayN (31 - m) →
    minCut F w c (sub m) + minCut F w c {A} ≤ minCut F w c (insert A (sub m))
  yb : ∀ m < 32, rayN m ≤ rayN (31 - m) →
    minCut F w c (sub m) + minCut F w c {B} ≤ minCut F w c (insert B (sub m))

variable {w : Sym2 V → ℝ} {F : Finset (Sym2 V)} {c : V → Option Label} {k : ℝ}

theorem Phi.of_minCut_eq {F' : Finset (Sym2 V)} {c' : V → Option Label} (hΦ : Phi w F c k)
    (hF' : Forest F') (hw' : ∀ e ∈ F', 0 ≤ w e)
    (h : ∀ I, minCut F' w c' I = minCut F w c I) : Phi w F' c' k where
  forest := hF'
  nonneg := hw'
  ray := fun m hm => by unfold zvec; rw [h]; exact hΦ.ray m hm
  ab := by rw [h, h, h]; exact hΦ.ab
  ya := fun m hm hr => by rw [h, h, h]; exact hΦ.ya m hm hr
  yb := fun m hm hr => by rw [h, h, h]; exact hΦ.yb m hm hr

theorem Phi.split {F₁ F₂ : Finset (Sym2 V)} (hΦ : Phi w (F₁ ∪ F₂) c k) (hd : Disjoint F₁ F₂)
    (hsh : ∀ v, Touches F₁ v → Touches F₂ v → c v ≠ none) :
    ∃ k₁ k₂ : ℝ, 0 ≤ k₁ ∧ 0 ≤ k₂ ∧ k₁ + k₂ = k ∧ Phi w F₁ c k₁ ∧ Phi w F₂ c k₂ := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hsum, hR₁, hR₂⟩ := ray_split hΦ.nonneg hd hsh hΦ.ray
  have hw₁ : ∀ e ∈ F₁, 0 ≤ w e := fun e he => hΦ.nonneg e (mem_union_left _ he)
  have hw₂ : ∀ e ∈ F₂, 0 ≤ w e := fun e he => hΦ.nonneg e (mem_union_right _ he)
  have hab := hΦ.ab
  rw [minCut_union hd hsh, minCut_union hd hsh, minCut_union hd hsh] at hab
  have sab : ∀ (G : Finset (Sym2 V)), (∀ e ∈ G, 0 ≤ w e) →
      minCut G w c {A, B} ≤ minCut G w c {A} + minCut G w c {B} := by
    intro G hG
    have := subadd G w hG c {A} {B}
    rwa [← Finset.insert_eq] at this
  have sins : ∀ (G : Finset (Sym2 V)), (∀ e ∈ G, 0 ≤ w e) → ∀ (a : Label) (m : ℕ),
      minCut G w c (insert a (sub m)) ≤ minCut G w c (sub m) + minCut G w c {a} := by
    intro G hG a m
    have := subadd G w hG c {a} (sub m)
    rw [← Finset.insert_eq] at this
    linarith
  have hya : ∀ m < 32, rayN m ≤ rayN (31 - m) →
      minCut F₁ w c (sub m) + minCut F₂ w c (sub m) + (minCut F₁ w c {A} + minCut F₂ w c {A}) ≤
        minCut F₁ w c (insert A (sub m)) + minCut F₂ w c (insert A (sub m)) := by
    intro m hm hr
    have := hΦ.ya m hm hr
    rwa [minCut_union hd hsh, minCut_union hd hsh, minCut_union hd hsh] at this
  have hyb : ∀ m < 32, rayN m ≤ rayN (31 - m) →
      minCut F₁ w c (sub m) + minCut F₂ w c (sub m) + (minCut F₁ w c {B} + minCut F₂ w c {B}) ≤
        minCut F₁ w c (insert B (sub m)) + minCut F₂ w c (insert B (sub m)) := by
    intro m hm hr
    have := hΦ.yb m hm hr
    rwa [minCut_union hd hsh, minCut_union hd hsh, minCut_union hd hsh] at this
  refine ⟨k₁, k₂, hk₁, hk₂, hsum,
    ⟨hΦ.forest.mono subset_union_left, hw₁, hR₁, ?_, ?_, ?_⟩,
    ⟨hΦ.forest.mono subset_union_right, hw₂, hR₂, ?_, ?_, ?_⟩⟩
  · have := sab F₂ hw₂; linarith
  · intro m hm hr; have := hya m hm hr; have := sins F₂ hw₂ A m; linarith
  · intro m hm hr; have := hyb m hm hr; have := sins F₂ hw₂ B m; linarith
  · have := sab F₁ hw₁; linarith
  · intro m hm hr; have := hya m hm hr; have := sins F₁ hw₁ A m; linarith
  · intro m hm hr; have := hyb m hm hr; have := sins F₁ hw₁ B m; linarith

/-! ### Exchange lemmas -/

/-- Given an optimal cut `σi` for `{i}`, every label set `I` has an optimal cut that agrees with
the boundary condition of `i` wherever `σi` is `true`. -/
theorem exists_opt_avoiding (hw : ∀ e ∈ F, 0 ≤ w e) (i : Label) (σi : V → Bool)
    (hσi : Respects c {i} σi) (hopt : cutWeight F w σi ≤ minCut F w c {i}) (I : Finset Label) :
    ∃ σ, Respects c I σ ∧ cutWeight F w σ ≤ minCut F w c I ∧
      ∀ u, σi u = true → σ u = decide (i ∈ I) := by
  obtain ⟨σI, hσI, eI⟩ := exists_opt F w c I
  by_cases hi : i ∈ I
  · let σ : V → Bool := fun v => σI v || σi v
    let ρ : V → Bool := fun v => σI v && σi v
    have hρ : Respects c {i} ρ := by
      intro v l hv
      show (σI v && σi v) = _
      rw [hσI v l hv, hσi v l hv]
      by_cases hl : l = i <;> simp [hl, hi]
    have hσ : Respects c I σ := by
      intro v l hv
      show (σI v || σi v) = _
      rw [hσI v l hv, hσi v l hv]
      by_cases hl : l = i <;> simp [hl, hi]
    have h := cutWeight_add_le (F := F) (w := w) (σ₁ := σI) (σ₂ := σi) (τ₁ := σ) (τ₂ := ρ) hw
      (fun x y _ => xr_or_and _ _ _ _)
    have := minCut_le (F := F) (w := w) hρ
    refine ⟨σ, hσ, by linarith, fun u hu => ?_⟩
    show (σI u || σi u) = _
    simp [hu, hi]
  · let σ : V → Bool := fun v => σI v && !σi v
    let ρ : V → Bool := fun v => σi v && !σI v
    have hρ : Respects c {i} ρ := by
      intro v l hv
      show (σi v && !σI v) = _
      rw [hσI v l hv, hσi v l hv]
      by_cases hl : l = i <;> simp [hl, hi]
    have hσ : Respects c I σ := by
      intro v l hv
      show (σI v && !σi v) = _
      rw [hσI v l hv, hσi v l hv]
      by_cases hl : l = i <;> simp [hl, hi]
    have h := cutWeight_add_le (F := F) (w := w) (σ₁ := σI) (σ₂ := σi) (τ₁ := σ) (τ₂ := ρ) hw
      (fun x y _ => xr_diff_diff _ _ _ _)
    have := minCut_le (F := F) (w := w) hρ
    refine ⟨σ, hσ, by linarith, fun u hu => ?_⟩
    show (σI u && !σi u) = _
    simp [hu, hi]

/-- Adding the `a`-terminals to a cut that contains the neighbour `u` of an `a`-terminal `t`
gains twice the weight of the edge `s(t, u)`. -/
theorem alpha (hw : ∀ e ∈ F, 0 ≤ w e) {a : Label} {I : Finset Label} (ha : a ∉ I)
    {σ : V → Bool} (hσ : Respects c I σ) {t u : V} (htu : s(t, u) ∈ F) (hct : c t = some a)
    (hcu : c u = none) (hσu : σ u = true) :
    minCut F w c (insert a I) + 2 * w s(t, u) ≤ cutWeight F w σ + cutWeight F w (tau c a) := by
  let ρ : V → Bool := fun v => σ v || tau c a v
  have hρ : Respects c (insert a I) ρ := by
    intro v l hv
    show (σ v || tau c a v) = _
    rw [hσ v l hv]
    by_cases hl : l = a <;> by_cases hI : l ∈ I <;> simp [tau, hv, hl, hI]
  have st : σ t = false := by rw [hσ t a hct]; simp [ha]
  have tt : tau c a t = true := by simp [tau, hct]
  have tu : tau c a u = false := by simp [tau, hcu]
  have h1 := cutWeight_erase_add (w := w) htu σ
  have h2 := cutWeight_erase_add (w := w) htu (tau c a)
  have h3 := cutWeight_erase_add (w := w) htu ρ
  have ρt : ρ t = true := by show (σ t || tau c a t) = true; simp [tt]
  have ρu : ρ u = true := by show (σ u || tau c a u) = true; simp [hσu]
  rw [st, hσu] at h1
  rw [tt, tu] at h2
  rw [ρt, ρu] at h3
  have e1 : (xr false true : ℝ) = 1 := by simp [xr]
  have e2 : (xr true false : ℝ) = 1 := by simp [xr]
  have e3 : (xr true true : ℝ) = 0 := by simp [xr]
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  have h4 := cutWeight_le_add (F := F.erase s(t, u)) (w := w) (σ₁ := σ) (σ₂ := tau c a) (τ := ρ)
    (fun e he => hw e (Finset.mem_of_mem_erase he)) (fun x y _ => xr_or_le _ _ _ _)
  have := minCut_le (F := F) (w := w) hρ
  linarith

/-! ### The normal form is contradictory -/

theorem no_normal_form (hcyc : CyclicFiveValid.{u}) (hk : 0 < k) (hΦ : Phi w F c k)
    (hpos : ∀ e ∈ F, 0 < w e)
    (hnocc : ∀ x y, s(x, y) ∈ F → c x ≠ none → c y ≠ none → False)
    (hnoleaf : ∀ u, c u = none → ∀ e ∈ F, u ∈ e → ∃ e' ∈ F, u ∈ e' ∧ e' ≠ e)
    (hN : ∀ (i : Label) (t u : V) (σ : V → Bool), c t = some i → s(t, u) ∈ F →
      Respects c {i} σ → cutWeight F w σ ≤ minCut F w c {i} → σ u = false) : False := by
  classical
  have hw := hΦ.nonneg
  -- every label's singleton value is attained by cutting at its terminals
  have hB : ∀ i, cutWeight F w (tau c i) ≤ minCut F w c {i} := by
    intro i
    obtain ⟨σ, hσ, e⟩ := exists_opt F w c {i}
    rw [← e]
    apply cutWeight_le_of_edgewise hw
    intro x y hxy
    by_cases hx : c x = some i <;> by_cases hy : c y = some i
    · simp [tau, hx, hy]
    · have sx : σ x = true := by rw [hσ x i hx]; simp
      have sy : σ y = false := hN i x y σ hx hxy hσ e.le
      simp [tau, hx, hy, sx, sy]
    · have hyx : s(y, x) ∈ F := by rwa [Sym2.eq_swap]
      have sy : σ y = true := by rw [hσ y i hy]; simp
      have sx : σ x = false := hN i y x σ hy hyx hσ e.le
      simp [tau, hx, hy, sx, sy]
    · simp [tau, hx, hy]
  -- neighbours of X terminals are exterior in every optimal cut for the fixed sets
  have hα : ∀ m < 32, rayN m ≤ rayN (31 - m) → ∀ σ : V → Bool, Respects c (sub m) σ →
      cutWeight F w σ ≤ minCut F w c (sub m) → ∀ t u, IsX (c t) → s(t, u) ∈ F → σ u = false := by
    intro m hm hray σ hσ hopt t u hX htu
    by_contra h
    have hσu : σ u = true := by simpa using h
    have hct : c t ≠ none := fun h => not_isX_none (h ▸ hX)
    have hcu : c u = none := by
      by_contra hcu
      exact hnocc t u htu hct hcu
    have hp := hpos _ htu
    rcases hX with hA | hB'
    · have h1 := alpha hw (A_notMem_sub m) hσ htu hA hcu hσu
      have h2 := hΦ.ya m hm hray
      have h3 := hB A
      linarith
    · have h1 := alpha hw (B_notMem_sub m) hσ htu hB' hcu hσu
      have h2 := hΦ.yb m hm hray
      have h3 := hB B
      linarith
  -- generalized X sites
  let P : Set V := {u | c u = none ∧ ∃ r, s(u, r) ∈ F ∧ ∀ x ∈ Side F u r, ¬ IsHeavy (c x)}
  have hβ : ∀ m < 32, rayN m ≤ rayN (31 - m) → ∀ σ : V → Bool, Respects c (sub m) σ →
      cutWeight F w σ ≤ minCut F w c (sub m) → ∀ u ∈ P, σ u = false := by
    intro m hm hray σ hσ hopt u hu
    obtain ⟨hcu, r, hur, hpure⟩ := hu
    by_contra h
    have hσu : σ u = true := by simpa using h
    have hunot : u ∉ Side F u r := notMem_side hΦ.forest hur
    let dS : V → Bool := fun v => decide (v ∈ Side F u r)
    let nN : V → Bool := fun v => decide (c v = none)
    let iX : V → Bool := fun v => decide (IsX (c v))
    let σ' : V → Bool := fun v => σ v || (dS v && nN v)
    let ρ : V → Bool := fun v => iX v || (dS v && nN v && !σ v)
    have hin : ∀ v, v ∈ Side F u r → ∀ l, c v = some l → IsX (some l) ∧ σ v = false := by
      intro v hv l hl
      have hX : IsX (some l) := by
        rcases isX_or_isHeavy l with h | h
        · exact h
        · exact absurd (hl ▸ h) (hpure v hv)
      refine ⟨hX, ?_⟩
      rw [hσ v l hl]
      simp [not_mem_sub_of_isX hX m]
    have hcol : ∀ v, dS v = true → nN v = false → iX v = true ∧ σ v = false := by
      intro v h1 h2
      have hv : v ∈ Side F u r := of_decide_eq_true h1
      have hc : c v ≠ none := of_decide_eq_false h2
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hc
      obtain ⟨hX, hs⟩ := hin v hv l hl
      exact ⟨decide_eq_true (hl ▸ hX), hs⟩
    have hunc : ∀ v, nN v = true → iX v = false := by
      intro v h1
      have hc : c v = none := of_decide_eq_true h1
      exact decide_eq_false (hc ▸ not_isX_none)
    have hσ' : Respects c (sub m) σ' := by
      intro v l hv
      have : nN v = false := decide_eq_false (by rw [hv]; simp)
      show (σ v || (dS v && nN v)) = _
      rw [this, hσ v l hv]; simp
    have hρ : Respects c {A, B} ρ := by
      intro v l hv
      have : nN v = false := decide_eq_false (by rw [hv]; simp)
      show (iX v || (dS v && nN v && !σ v)) = _
      rw [this]
      simp [iX, hv, IsX]
    have hur_edge : xr (σ' u) (σ' r) + xr (ρ u) (ρ r) ≤ xr (σ u) (σ r) + xr (iX u) (iX r) := by
      have du : dS u = false := decide_eq_false hunot
      have dr : dS r = true := decide_eq_true (side_self F u r)
      have nu : nN u = true := decide_eq_true hcu
      have iu : iX u = false := hunc u nu
      have := beta_special (σ r) (nN r) (iX r) (hcol r dr) (hunc r)
      show xr (σ u || (dS u && nN u)) (σ r || (dS r && nN r)) +
        xr (iX u || (dS u && nN u && !σ u)) (iX r || (dS r && nN r && !σ r)) ≤
        xr (σ u) (σ r) + xr (iX u) (iX r)
      rw [du, dr, nu, iu, hσu]
      exact this
    have h1 : cutWeight F w σ' + cutWeight F w ρ ≤ cutWeight F w σ + cutWeight F w iX := by
      apply cutWeight_add_le hw
      intro x y hxy
      by_cases heq : s(x, y) = s(u, r)
      · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hur_edge
        · rw [xr_comm (σ' _), xr_comm (ρ _), xr_comm (σ _), xr_comm (iX _)]
          exact hur_edge
      · exact beta_gen (σ x) (σ y) (nN x) (nN y) (iX x) (iX y) (dS x) (dS y)
          (decide_eq_decide.2 (side_iff hxy heq)) (hcol x) (hcol y)
          (fun ⟨hx, hy⟩ => hnocc x y hxy (of_decide_eq_false hx) (of_decide_eq_false hy))
          (hunc x) (hunc y)
    have h2 : cutWeight F w iX ≤ cutWeight F w (tau c A) + cutWeight F w (tau c B) := by
      apply cutWeight_le_add hw
      intro x y _
      have e : ∀ v, iX v = (tau c A v || tau c B v) := fun v => by
        by_cases h1 : c v = some A <;> by_cases h2 : c v = some B <;> simp [iX, tau, IsX, h1, h2]
      rw [e x, e y]
      exact xr_or_le _ _ _ _
    have h3 := minCut_le (F := F) (w := w) hρ
    have h4 := hΦ.ab
    have h5 := hB A
    have h6 := hB B
    have hopt' : cutWeight F w σ' ≤ minCut F w c (sub m) := by linarith
    obtain ⟨q, hq, e, he, hqe, huniq⟩ := exists_leaf_in_side hΦ.forest _ u r hur le_rfl
    have hcq : c q ≠ none := by
      intro hcq
      obtain ⟨e', he', hqe', hne⟩ := hnoleaf q hcq e he hqe
      exact hne (huniq e' he' hqe')
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hcq
    have hqX : IsX (c q) := hl ▸ (hin q hq l hl).1
    obtain ⟨y, rfl⟩ : ∃ y, e = s(q, y) := ⟨Sym2.Mem.other hqe, (Sym2.other_spec hqe).symm⟩
    have hcy : c y = none := by
      by_contra hcy
      exact hnocc q y he hcq hcy
    have hy : σ' y = true := by
      by_cases heq : s(q, y) = s(u, r)
      · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hq hunot
        · show (σ y || (dS y && nN y)) = true
          simp [hσu]
      · have hyS : y ∈ Side F u r := side_step hq he heq
        have d : dS y = true := decide_eq_true hyS
        have n : nN y = true := decide_eq_true hcy
        show (σ y || (dS y && nN y)) = true
        simp [d, n]
    have := hα m hm hray σ' hσ' hopt' q y hqX he
    rw [hy] at this
    cases this
  -- pin all generalized X sites
  let c' : V → Option Label := fun v => if v ∈ P then some A else c v
  have hP : ∀ v ∈ P, c v = none := fun v hv => hv.1
  have hc'P : ∀ v, v ∈ P → c' v = some A := fun v hv => by simp [c', hv]
  have hc'n : ∀ v, v ∉ P → c' v = c v := fun v hv => by simp [c', hv]
  have dom : ∀ m < 32, k * ray m ≤ zvec F w c' m := by
    intro m hm
    rw [← hΦ.ray m hm]
    unfold zvec
    apply le_minCut
    intro σ hσ
    apply minCut_le
    intro v l hv
    have hvP : v ∉ P := fun h => by rw [hP v h] at hv; cases hv
    exact hσ v l (by rw [hc'n v hvP]; exact hv)
  have fixed : ∀ m < 32, rayN m ≤ rayN (31 - m) → zvec F w c' m = k * ray m := by
    intro m hm hray
    refine le_antisymm ?_ (dom m hm)
    obtain ⟨σ, hσ, e⟩ := exists_opt F w c (sub m)
    have hσ' : Respects c' (sub m) σ := by
      intro v l hv
      by_cases hvP : v ∈ P
      · rw [hc'P v hvP] at hv
        cases hv
        rw [hβ m hm hray σ hσ e.le v hvP]
        simp [A_notMem_sub]
      · exact hσ v l (by rw [← hc'n v hvP]; exact hv)
    have := minCut_le (F := F) (w := w) hσ'
    rw [e] at this
    rw [← hΦ.ray m hm]
    exact this
  have hR' : RayK F w c' k := pin_rigidity F w hw c' hcyc k dom fixed
  have hheavy' : ∀ v, IsHeavy (c' v) → IsHeavy (c v) := by
    intro v hv
    by_cases hvP : v ∈ P
    · rw [hc'P v hvP] at hv
      exact absurd hv (IsX.not_heavy (Or.inl rfl))
    · rwa [hc'n v hvP] at hv
  have hheavy_ne : ∀ v, IsHeavy (c v) → c v ≠ none := by
    rintro v ⟨l, _, hl⟩ h
    rw [hl] at h; cases h
  have hCoarse : Coarse w F c' := by
    refine ⟨hΦ.forest, hpos, ?_, ?_⟩
    · rintro x y hxy ⟨hx, hy⟩
      exact hnocc x y hxy (hheavy_ne x (hheavy' x hx)) (hheavy_ne y (hheavy' y hy))
    · intro j hj
      have hjA : A ≠ j := by rintro rfl; revert hj; decide
      have htau : tau c' j = tau c j := by
        funext v
        by_cases hvP : v ∈ P
        · simp [tau, hc'P v hvP, hP v hvP, hjA]
        · simp [tau, hc'n v hvP]
      obtain ⟨m, hm, hsub, -⟩ := heavy_single j hj
      have a := hR' m hm
      have b := hΦ.ray m hm
      unfold zvec at a b
      rw [hsub] at a b
      rw [htau, a, ← b]
      exact hB j
  -- the outermost-X argument
  rcases Finset.eq_empty_or_nonempty F with h0 | ⟨e₀, he₀⟩
  · have := zvec31_le_zero (w := w) (F := F) (c := c) (by simp [h0])
    rw [hΦ.ray.at31] at this
    linarith
  · obtain ⟨p₀⟩ : Nonempty V := by
      revert he₀
      refine Sym2.ind (fun x _ _ => ⟨x⟩) e₀
    obtain ⟨y, q, hyq, hcy, -, hfree⟩ :=
      exists_pure_dart hcyc w F.card F c' k p₀ le_rfl hCoarse hk hR'
    have hyP : y ∉ P := fun h => by rw [hc'P y h] at hcy; cases hcy
    apply hyP
    refine ⟨by rw [← hc'n y hyP]; exact hcy, q, hyq, fun v hv hh => hfree v hv ?_⟩
    have hvP : v ∉ P := fun h => hheavy_ne v hh (hP v h)
    rw [hc'n v hvP]
    exact hh

/-! ### The descent -/

theorem no_realization_aux (hcyc : CyclicFiveValid.{u}) (w : Sym2 V → ℝ) :
    ∀ (n : ℕ) (F : Finset (Sym2 V)) (c : V → Option Label) (k : ℝ), F.card ≤ n → 0 < k →
      Phi w F c k → False := by
  intro n
  induction n with
  | zero =>
    intro F c k hcard hk hΦ
    have hF0 : F = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    have := zvec31_le_zero (w := w) (F := F) (c := c) (by simp [hF0])
    rw [hΦ.ray.at31] at this
    linarith
  | succ n ih =>
    intro F c k hcard hk hΦ
    have hw := hΦ.nonneg
    have hcard_erase : ∀ e ∈ F, (F.erase e).card ≤ n := fun e he => by
      have := Finset.card_erase_of_mem he
      omega
    have hF_erase : ∀ e, Forest (F.erase e) := fun e => hΦ.forest.mono (Finset.erase_subset _ _)
    have hw_erase : ∀ e, ∀ e' ∈ F.erase e, 0 ≤ w e' :=
      fun e e' he' => hw e' (Finset.mem_of_mem_erase he')
    -- R0: zero-weight edges can be erased
    by_cases h0 : ∃ e ∈ F, w e ≤ 0
    · obtain ⟨e, he, hwe⟩ := h0
      have hwe0 : w e = 0 := le_antisymm hwe (hw e he)
      refine ih (F.erase e) c k (hcard_erase e he) hk
        (hΦ.of_minCut_eq (hF_erase e) (hw_erase e) fun I => minCut_congr_cut (fun σ => ?_) I)
      unfold cutWeight
      rw [← Finset.add_sum_erase _ _ he, hwe0]
      simp
    have hpos : ∀ e ∈ F, 0 < w e := fun e he => not_le.1 fun h => h0 ⟨e, he, h⟩
    -- R1: split at a coloured vertex with two edges
    by_cases h1 : ∃ t, c t ≠ none ∧ ∃ e ∈ F, ∃ e' ∈ F, t ∈ e ∧ t ∈ e' ∧ e ≠ e'
    · obtain ⟨t, hct, e, he, e', he', hte, hte', hne⟩ := h1
      obtain ⟨x, rfl⟩ : ∃ x, e = s(t, x) := ⟨Sym2.Mem.other hte, (Sym2.other_spec hte).symm⟩
      obtain ⟨F₁, F₂, hU, hd, he1, hsh, -, hrest⟩ := exists_split_at hΦ.forest he
      have he'2 : e' ∈ F₂ := hrest e' he' hte' (Ne.symm hne)
      subst hU
      have hcardU : (F₁ ∪ F₂).card = F₁.card + F₂.card := Finset.card_union_of_disjoint hd
      have h1pos : 0 < F₁.card := Finset.card_pos.2 ⟨_, he1⟩
      have h2pos : 0 < F₂.card := Finset.card_pos.2 ⟨_, he'2⟩
      obtain ⟨k₁, k₂, hk₁, hk₂, hsum, hΦ₁, hΦ₂⟩ :=
        hΦ.split hd (fun v h1 h2 => by rw [hsh v h1 h2]; exact hct)
      by_cases hk1 : 0 < k₁
      · exact ih F₁ c k₁ (by omega) hk1 hΦ₁
      · exact ih F₂ c k₂ (by omega) (by linarith) hΦ₂
    have hdeg : ∀ t, c t ≠ none → ∀ e ∈ F, ∀ e' ∈ F, t ∈ e → t ∈ e' → e = e' := by
      intro t hct e he e' he' hte hte'
      by_contra hne
      exact h1 ⟨t, hct, e, he, e', he', hte, hte', hne⟩
    -- R2: an edge between two coloured vertices splits off and carries nothing
    by_cases h2 : ∃ x y, s(x, y) ∈ F ∧ c x ≠ none ∧ c y ≠ none
    · obtain ⟨x, y, hxy, hcx, hcy⟩ := h2
      have hU : ({s(x, y)} : Finset (Sym2 V)) ∪ F.erase s(x, y) = F := by
        rw [← Finset.insert_eq]; exact Finset.insert_erase hxy
      have hd : Disjoint ({s(x, y)} : Finset (Sym2 V)) (F.erase s(x, y)) := by
        rw [Finset.disjoint_singleton_left]; exact Finset.notMem_erase _ _
      have hsh : ∀ v, Touches ({s(x, y)} : Finset (Sym2 V)) v →
          Touches (F.erase s(x, y)) v → c v ≠ none := by
        rintro v ⟨e1, he1, hv1⟩ ⟨e2, he2, hv2⟩
        rw [Finset.mem_singleton] at he1
        subst he1
        obtain ⟨hne2, hmem2⟩ := Finset.mem_erase.1 he2
        have hcv : c v ≠ none := by
          rcases Sym2.mem_iff.1 hv1 with rfl | rfl <;> assumption
        exact absurd (hdeg v hcv e2 hmem2 _ hxy hv2 hv1) hne2
      have hΦ' : Phi w (({s(x, y)} : Finset (Sym2 V)) ∪ F.erase s(x, y)) c k := by
        rw [hU]; exact hΦ
      obtain ⟨k₁, k₂, hk₁, hk₂, hsum, hΦ₁, hΦ₂⟩ := hΦ'.split hd hsh
      have := single_edge_ray_le_zero hcx hcy hΦ₁.ray
      exact ih (F.erase s(x, y)) c k₂ (hcard_erase _ hxy) (by linarith) hΦ₂
    have hnocc : ∀ x y, s(x, y) ∈ F → c x ≠ none → c y ≠ none → False :=
      fun x y h hx hy => h2 ⟨x, y, h, hx, hy⟩
    -- R3: an uncoloured leaf can be erased
    by_cases h3 : ∃ u, c u = none ∧ ∃ e ∈ F, u ∈ e ∧ ∀ e' ∈ F, u ∈ e' → e' = e
    · obtain ⟨u, hcu, e, he, hue, huniq⟩ := h3
      obtain ⟨y, rfl⟩ : ∃ y, e = s(u, y) := ⟨Sym2.Mem.other hue, (Sym2.other_spec hue).symm⟩
      have hne : u ≠ y := hΦ.forest.ne he
      refine ih (F.erase s(u, y)) c k (hcard_erase _ he) hk
        (hΦ.of_minCut_eq (hF_erase _) (hw_erase _) fun I => ?_)
      apply le_antisymm
      · obtain ⟨σ, hσ, e⟩ := exists_opt F w c I
        rw [← e]
        exact (minCut_le hσ).trans (cutWeight_mono (Finset.erase_subset _ _) hw σ)
      · obtain ⟨σ', hσ', e'⟩ := exists_opt (F.erase s(u, y)) w c I
        let σ : V → Bool := Function.update σ' u (σ' y)
        have hσ : Respects c I σ := by
          intro v l hv
          have hvu : v ≠ u := by rintro rfl; rw [hcu] at hv; cases hv
          simp only [σ, Function.update_of_ne hvu]
          exact hσ' v l hv
        have hcut : cutWeight (F.erase s(u, y)) w σ = cutWeight (F.erase s(u, y)) w σ' :=
          cutWeight_congr fun e1 he1 x hx => by
            have hxu : x ≠ u := by
              rintro rfl
              obtain ⟨hne1, hmem1⟩ := Finset.mem_erase.1 he1
              exact hne1 (huniq e1 hmem1 hx)
            simp [σ, hxu]
        have h := cutWeight_erase_add (w := w) he σ
        have su : σ u = σ' y := by simp [σ]
        have sy : σ y = σ' y := by simp [σ, Ne.symm hne]
        rw [su, sy, xr_self, hcut, e'] at h
        have := minCut_le (F := F) (w := w) hσ
        simp only [Nat.cast_zero, zero_mul, zero_add] at h
        linarith
    have hnoleaf : ∀ u, c u = none → ∀ e ∈ F, u ∈ e → ∃ e' ∈ F, u ∈ e' ∧ e' ≠ e := by
      intro u hcu e he hue
      by_contra hno
      refine h3 ⟨u, hcu, e, he, hue, fun e' he' hue' => ?_⟩
      by_contra hne
      exact hno ⟨e', he', hue', hne⟩
    -- R4: absorb the neighbour of a terminal into its colour when an optimal cut allows it
    by_cases h4 : ∃ (i : Label) (t u : V) (σ : V → Bool), c t = some i ∧ s(t, u) ∈ F ∧
        Respects c {i} σ ∧ cutWeight F w σ ≤ minCut F w c {i} ∧ σ u = true
    · obtain ⟨i, t, u, σi, hct, htu, hσi, hopt, hσu⟩ := h4
      have hcu : c u = none := by
        by_contra hcu
        exact hnocc t u htu (by rw [hct]; simp) hcu
      have hne : t ≠ u := hΦ.forest.ne htu
      let c' : V → Option Label := Function.update c u (some i)
      have hc'u : c' u = some i := by simp [c']
      have hc'o : ∀ v, v ≠ u → c' v = c v := fun v hv => by simp [c', hv]
      refine ih (F.erase s(t, u)) c' k (hcard_erase _ htu) hk
        (hΦ.of_minCut_eq (hF_erase _) (hw_erase _) fun I => ?_)
      apply le_antisymm
      · obtain ⟨σ, hσ, hle, hu⟩ := exists_opt_avoiding hw i σi hσi hopt I
        have hσ' : Respects c' I σ := by
          intro v l hv
          by_cases hvu : v = u
          · subst hvu
            rw [hc'u] at hv
            cases hv
            exact hu v hσu
          · exact hσ v l (by rw [← hc'o v hvu]; exact hv)
        calc minCut (F.erase s(t, u)) w c' I ≤ cutWeight (F.erase s(t, u)) w σ := minCut_le hσ'
          _ ≤ cutWeight F w σ := cutWeight_mono (Finset.erase_subset _ _) hw σ
          _ ≤ _ := hle
      · obtain ⟨σ', hσ', e'⟩ := exists_opt (F.erase s(t, u)) w c' I
        have hσ : Respects c I σ' := by
          intro v l hv
          have hvu : v ≠ u := by rintro rfl; rw [hcu] at hv; cases hv
          exact hσ' v l (by rw [hc'o v hvu]; exact hv)
        have st : σ' t = decide (i ∈ I) := hσ' t i (by rw [hc'o t hne]; exact hct)
        have su : σ' u = decide (i ∈ I) := hσ' u i hc'u
        have h := cutWeight_erase_add (w := w) htu σ'
        rw [st, su, xr_self, e'] at h
        have := minCut_le (F := F) (w := w) hσ
        simp only [Nat.cast_zero, zero_mul, zero_add] at h
        linarith
    have hN : ∀ (i : Label) (t u : V) (σ : V → Bool), c t = some i → s(t, u) ∈ F →
        Respects c {i} σ → cutWeight F w σ ≤ minCut F w c {i} → σ u = false := by
      intro i t u σ hct htu hσ hopt
      by_contra hne
      exact h4 ⟨i, t, u, σ, hct, htu, hσ, hopt, by simpa using hne⟩
    exact no_normal_form hcyc hk hΦ hpos hnocc hnoleaf hN

/-! ### Main theorems -/

/-- **Layer 1, for forests.**  Assuming the purified five-party cyclic inequality for min-cut
functions of weighted graphs (`CyclicFiveValid`), no finite weighted forest realizes a positive
multiple of `S111`. -/
theorem no_forest_ray111_of_cyclic (hcyc : CyclicFiveValid.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (c : V → Option Label)
    (lam : ℝ) (hlam : 0 < lam) :
    ¬ ∀ I : Finset Label, minCut G.edgeFinset w c I = lam * S111 I := by
  intro h
  refine no_realization_aux hcyc w _ G.edgeFinset c (2 * lam) le_rfl (by positivity)
    ⟨forest_of_isAcyclic G hG, fun e he => hw e (by simpa using he), ?_, ?_, ?_, ?_⟩
  · intro m hm
    unfold zvec
    rw [h]
    simp only [S111, ray]
    rw [S111N_sub m hm]
    push_cast
    ring
  · rw [h, h, h]
    simp only [S111, S111N_A, S111N_B, S111N_AB]
    push_cast
    linarith
  · intro m hm hr
    rw [h, h, h]
    simp only [S111]
    rw [S111N_insert_A m hm hr, S111N_A]
    push_cast
    linarith
  · intro m hm hr
    rw [h, h, h]
    simp only [S111]
    rw [S111N_insert_B m hm hr, S111N_B]
    push_cast
    linarith

/-- **Layer 1.**  Assuming `CyclicFiveValid`, no finite weighted tree realizes a positive
multiple of `S111`. -/
theorem no_tree_ray111_of_cyclic (hcyc : CyclicFiveValid.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (c : V → Option Label)
    (lam : ℝ) (hlam : 0 < lam) :
    ¬ ∀ I : Finset Label, minCut G.edgeFinset w c I = lam * S111 I :=
  no_forest_ray111_of_cyclic hcyc G hG.isAcyclic w hw c lam hlam

/-- **Main theorem (no non-standard hypotheses).**  For every `lam > 0` there is no finite tree
`G` with nonnegative edge weights `w` and partial colouring `c` of its vertices by the seven
labels (any label on any number of vertices) whose min-cut function equals `lam * S111` on all
label sets. -/
theorem no_tree_ray111 {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (c : V → Option Label) (lam : ℝ) (hlam : 0 < lam) :
    ¬ ∀ I : Finset Label, minCut G.edgeFinset w c I = lam * S111 I :=
  no_tree_ray111_of_cyclic cyclicFiveValid G hG w hw c lam hlam

/-- The same statement for forests (connectedness is not used). -/
theorem no_forest_ray111 {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (c : V → Option Label) (lam : ℝ) (hlam : 0 < lam) :
    ¬ ∀ I : Finset Label, minCut G.edgeFinset w c I = lam * S111 I :=
  no_forest_ray111_of_cyclic cyclicFiveValid G hG w hw c lam hlam

end Ray111
