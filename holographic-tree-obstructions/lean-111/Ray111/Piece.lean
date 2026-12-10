module

public import Ray111.Ineq
public import Ray111.Forest

/-!
# Pieces: sub-edge-sets of a coloured weighted forest

Shared notions for the descent arguments: X-coloured (`A` or `B`) and heavy-coloured vertices,
realization of a multiple of the five-party ray, and the extremality splitting lemma.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Ray111

open Finset Label

/-- Coloured `A` or `B` (the exterior label `X` of the five-party picture). -/
def IsX (o : Option Label) : Prop := o = some A ∨ o = some B

/-- Coloured by one of the heavy labels `C, D, E, F, O`. -/
def IsHeavy (o : Option Label) : Prop := ∃ l ∈ heavy, o = some l

theorem IsX.not_heavy {o : Option Label} (h : IsX o) : ¬ IsHeavy o := by
  rintro ⟨l, hl, rfl⟩
  rcases h with h | h <;> · cases h; revert hl; decide

theorem isX_or_isHeavy (l : Label) : IsX (some l) ∨ IsHeavy (some l) := by
  cases l
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  all_goals exact Or.inr ⟨_, by decide, rfl⟩

theorem not_isX_none : ¬ IsX none := by rintro (h | h) <;> cases h

theorem mem_sub31_of_not_isX {l : Label} (h : ¬ IsX (some l)) : l ∈ sub 31 := by
  rcases isX_or_isHeavy l with h' | ⟨l', hl', e⟩
  · exact absurd h' h
  · cases e
    have : ∀ l ∈ heavy, l ∈ sub 31 := by decide
    exact this _ hl'

theorem not_mem_sub_of_isX {l : Label} (h : IsX (some l)) (m : ℕ) : l ∉ sub m := by
  rcases h with h | h <;> cases h
  · exact A_notMem_sub m
  · exact B_notMem_sub m

section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {w : Sym2 V → ℝ} {F : Finset (Sym2 V)} {c : V → Option Label}

/-- The piece `(F, c)` realizes `k` times the five-party ray. -/
def RayK (F : Finset (Sym2 V)) (w : Sym2 V → ℝ) (c : V → Option Label) (k : ℝ) : Prop :=
  ∀ m < 32, zvec F w c m = k * ray m

theorem RayK.at31 {k : ℝ} (h : RayK F w c k) : zvec F w c 31 = k := by
  have := h 31 (by norm_num); simpa [ray, rayN] using this

theorem cutWeight_erase_add {x y : V} (h : s(x, y) ∈ F) (σ : V → Bool) :
    cutWeight F w σ = (xr (σ x) (σ y) : ℝ) * w s(x, y) + cutWeight (F.erase s(x, y)) w σ := by
  unfold cutWeight
  rw [← Finset.add_sum_erase _ _ h]; rfl

theorem minCut_congr_cut {F' : Finset (Sym2 V)} {L : Type*} [DecidableEq L] {c : V → Option L}
    (h : ∀ σ, cutWeight F' w σ = cutWeight F w σ) (I : Finset L) :
    minCut F' w c I = minCut F w c I := by
  have : cutWeight F' w = cutWeight F w := funext h
  unfold minCut; rw [this]

/-- Extremality: if two pieces glued along coloured vertices add up to a multiple of the ray,
each of them is a nonnegative multiple of the ray. -/
theorem ray_split {F₁ F₂ : Finset (Sym2 V)} (hw : ∀ e ∈ F₁ ∪ F₂, 0 ≤ w e) (hd : Disjoint F₁ F₂)
    (hsh : ∀ v, Touches F₁ v → Touches F₂ v → c v ≠ none) {k : ℝ}
    (h : RayK (F₁ ∪ F₂) w c k) :
    ∃ k₁ k₂ : ℝ, 0 ≤ k₁ ∧ 0 ≤ k₂ ∧ k₁ + k₂ = k ∧ RayK F₁ w c k₁ ∧ RayK F₂ w c k₂ := by
  have hw₁ : ∀ e ∈ F₁, 0 ≤ w e := fun e he => hw e (Finset.mem_union_left _ he)
  have hw₂ : ∀ e ∈ F₂, 0 ≤ w e := fun e he => hw e (Finset.mem_union_right _ he)
  have hsum : ∀ m < 32, zvec F₁ w c m + zvec F₂ w c m = k * ray m := by
    intro m hm
    rw [← h m hm]; unfold zvec; rw [minCut_union hd hsh]
  obtain ⟨e₁, e₂⟩ := eq30_of_sum _ _ k (zvec_ineq30 F₁ w hw₁ c) (zvec_ineq30 F₂ w hw₂ c) hsum
  refine ⟨zvec F₁ w c 31, zvec F₂ w c 31, zvec_nonneg F₁ w hw₁ c 31, zvec_nonneg F₂ w hw₂ c 31, ?_,
    ray_of_eq30 _ (zvec_zero F₁ w hw₁ c) e₁, ray_of_eq30 _ (zvec_zero F₂ w hw₂ c) e₂⟩
  have := hsum 31 (by norm_num); simpa [ray, rayN] using this

/-- If no edge touches an X-coloured vertex, the full heavy set costs nothing. -/
theorem zvec31_le_zero (h : ∀ e ∈ F, ∀ x ∈ e, ¬ IsX (c x)) : zvec F w c 31 ≤ 0 := by
  classical
  let σ : V → Bool := fun v => decide (¬ IsX (c v))
  have hσ : Respects c (sub 31) σ := by
    intro v l hv
    by_cases hx : IsX (c v)
    · have : l ∉ sub 31 := not_mem_sub_of_isX (hv ▸ hx) 31
      simp [σ, hx, this]
    · have : l ∈ sub 31 := mem_sub31_of_not_isX (hv ▸ hx)
      simp [σ, hx, this]
  have : cutWeight F w σ = cutWeight F w (fun _ => true) :=
    cutWeight_congr fun e he x hx => by simp [σ, h e he x hx]
  rw [cutWeight_const] at this
  exact this ▸ minCut_le hσ

/-- Indicator of the vertices coloured `j`. -/
noncomputable def tau (c : V → Option Label) (j : Label) : V → Bool :=
  fun v => decide (c v = some j)

theorem respects_tau (c : V → Option Label) (j : Label) : Respects c {j} (tau c j) := by
  intro v l hv
  simp [tau, hv]

/-- A single edge between two coloured vertices cannot realize a positive multiple of the ray. -/
theorem single_edge_ray_le_zero {x y : V} {k : ℝ} (hx : c x ≠ none) (hy : c y ≠ none)
    (h : RayK {s(x, y)} w c k) : k ≤ 0 := by
  obtain ⟨lx, hlx⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨ly, hly⟩ := Option.ne_none_iff_exists'.1 hy
  have key : ∀ lx ly : Label, ∃ j ∈ heavy, j ≠ lx ∧ j ≠ ly := by decide
  obtain ⟨j, hj, hjx, hjy⟩ := key lx ly
  obtain ⟨m, hm, hsub, hray⟩ := heavy_single j hj
  have h1 := h m hm
  have h2 : zvec {s(x, y)} w c m ≤ cutWeight {s(x, y)} w (tau c j) := by
    unfold zvec; rw [hsub]; exact minCut_le (respects_tau c j)
  have h3 : cutWeight {s(x, y)} w (tau c j) = 0 := by
    have tx : tau c j x = false := by simp [tau, hlx, Ne.symm hjx]
    have ty : tau c j y = false := by simp [tau, hly, Ne.symm hjy]
    simp [cutWeight, tx, ty]
  rw [h1, h3] at h2
  simpa [ray, hray] using h2

end

end Ray111
