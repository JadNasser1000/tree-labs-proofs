module
public import Eq12.FiniteBlock

@[expose] public section
noncomputable section
open scoped Classical
namespace Spriet.Eq12
variable {X Y : Type*} [CommGroup X] [CommGroup Y]

/-- Invariance in each coordinate of a phase-space array. -/
def periodic (H : Subgroup X) (K : Subgroup Y) (f : X → Y → ℝ) : Prop :=
  (∀ x y s, s ∈ H → f (x*s) y = f x y) ∧ (∀ x y t, t ∈ K → f x (y*t) = f x y)

omit [CommGroup Y] in
/-- The minimum over a finite position fiber is attained. -/
theorem fiber_minimum [Finite X] (H : Subgroup X) (f : X → Y → ℝ) :
    ∃ m : X → Y → ℝ, (∀ x y s, s ∈ H → m x y ≤ f (x*s) y) ∧
      (∀ x y, ∃ s ∈ H, m x y = f (x*s) y) := by
  let := Fintype.ofFinite H
  have he (x : X) (y : Y) := Finset.exists_min_image (Finset.univ : Finset H)
    (fun s : H => f (x*s) y) Finset.univ_nonempty
  choose a _ ha using he
  exact ⟨fun x y => f (x * a x y) y, fun x y s hs => ha x y ⟨s,hs⟩ (Finset.mem_univ _),
    fun x y => ⟨a x y, (a x y).property, rfl⟩⟩

/-- The fiber minimum has the larger position period and retains all original frequency periods. -/
theorem minimum_periodic {H : Subgroup X} {K : Subgroup Y} {m f : X → Y → ℝ}
    (hl : ∀ x y s, s ∈ H → m x y ≤ f (x*s) y)
    (he : ∀ x y, ∃ s ∈ H, m x y = f (x*s) y)
    (hk : ∀ x y t, t ∈ K → f x (y*t) = f x y) : periodic H K m := by
  constructor
  · intro x y t ht
    apply le_antisymm
    · obtain ⟨s,hs,hm⟩ := he x y
      rw [hm]
      simpa [mul_assoc] using hl (x*t) y (t⁻¹*s) (H.mul_mem (H.inv_mem ht) hs)
    · obtain ⟨s,hs,hm⟩ := he (x*t) y
      rw [hm,mul_assoc]
      exact hl x y (t*s) (H.mul_mem ht hs)
  · intro x y t ht
    apply le_antisymm
    · obtain ⟨s,hs,hm⟩ := he x y
      simpa [hm,hk _ _ _ ht] using hl x (y*t) s hs
    · obtain ⟨s,hs,hm⟩ := he x (y*t)
      rw [hm,hk _ _ _ ht]
      exact hl x y s hs

/-- DLR Lemma 6.2. A nonnegative sum along opposed subgroup filtrations has a
nonnegative summand at every level with precisely the required invariance. -/
theorem periodic_cone [Finite X] (n : ℕ) (H : Fin (n+1) → Subgroup X)
    (K : Fin (n+1) → Subgroup Y) (hm : Monotone H) (km : Antitone K)
    (f : Fin (n+1) → X → Y → ℝ) (hf : ∀ i, periodic (H i) (K i) (f i))
    (hn : ∀ x y, 0 ≤ ∑ i, f i x y) :
    ∃ g : Fin (n+1) → X → Y → ℝ,
      (∀ i, periodic (H i) (K i) (g i)) ∧ (∀ i x y, 0 ≤ g i x y) ∧
      (∀ x y, ∑ i, g i x y = ∑ i, f i x y) := by
  induction n with
  | zero =>
    exact ⟨f,hf,fun i x y => by have hi : i = 0 := Fin.ext (by omega); simpa [hi] using hn x y,fun _ _ => rfl⟩
  | succ n ih =>
    let j : Fin (n+2) := (0 : Fin (n+1)).succ
    obtain ⟨m,hl,he⟩ := fiber_minimum (H j) (f 0)
    have hp := minimum_periodic hl he (hf 0).2
    let first := fun x y => f 0 x y - m x y
    have pfirst : periodic (H 0) (K 0) first :=
      ⟨fun x y s hs => by change f 0 (x*s) y - m (x*s) y = _; rw [(hf 0).1 _ _ _ hs,hp.1 _ _ _ (hm (Fin.zero_le j) hs)],
       fun x y t ht => by change f 0 x (y*t) - m x (y*t) = _; rw [(hf 0).2 _ _ _ ht,hp.2 _ _ _ ht]⟩
    have nfirst (x : X) (y : Y) : 0 ≤ first x y := sub_nonneg.mpr (by simpa using hl x y 1 (H j).one_mem)
    let tail := fun (i : Fin (n+1)) x y => f i.succ x y + if i = 0 then m x y else 0
    have ptail (i : Fin (n+1)) : periodic (H i.succ) (K i.succ) (tail i) := by
      by_cases h : i = 0
      · subst i
        constructor
        · intro x y s hs
          simp only [tail,ite_true,(hf _).1 _ _ _ hs,hp.1 _ _ _ hs]
        · intro x y t ht
          simp only [tail,ite_true,(hf _).2 _ _ _ ht,hp.2 _ _ _ (km (Fin.zero_le _) ht)]
      · simpa only [tail,ite_eq_right h,add_zero] using hf i.succ
    have sumtail (x : X) (y : Y) :
        ∑ i, tail i x y = (∑ i : Fin (n+1), f i.succ x y) + m x y := by
      simp [tail,Finset.sum_add_distrib]
    have ntail (x : X) (y : Y) : 0 ≤ ∑ i, tail i x y := by
      obtain ⟨s,hs,hsmin⟩ := he x y
      have hrest (i : Fin (n+1)) : f i.succ (x*s) y = f i.succ x y :=
        (hf i.succ).1 _ _ _ (hm (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)) hs)
      have h := hn (x*s) y
      rw [Fin.sum_univ_succ] at h
      simp only [hrest, ← hsmin] at h
      simpa [sumtail,add_comm] using h
    obtain ⟨g,pg,ng,sg⟩ := ih (fun i => H i.succ) (fun i => K i.succ)
      (fun _ _ h => hm (Fin.succ_le_succ_iff.mpr h)) (fun _ _ h => km (Fin.succ_le_succ_iff.mpr h))
      tail ptail ntail
    refine ⟨Fin.cases first g, Fin.cases pfirst (fun i => pg i), Fin.cases nfirst (fun i => ng i), ?_⟩
    intro x y
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => f i x y)]
    simp only [Fin.cases_zero,Fin.cases_succ,sg,sumtail,first]
    ring

end Spriet.Eq12
