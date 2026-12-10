module
/- The compact-set tube and subgroup generation arguments adapt Mathlib's
Topology.Algebra.OpenSubgroup. Copyright (c) 2019 Johan Commelin.
Authors Johan Commelin, Nailin Guan, Yi Song, Xuchun Li. Apache 2.0. -/
public import Spriet.IncidenceSynthesis
public import Mathlib.Topology.Algebra.OpenSubgroup
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Pointwise
namespace Spriet
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
lemma compact_open_right_tube {W : Set G} (hc : IsCompact W) (ho : IsOpen W) : ∃ T ∈ 𝓝 (1 : G), W * T ⊆ W := by
  apply hc.induction_on (p := fun S ↦ ∃ T ∈ 𝓝 (1 : G), S * T ⊆ W)
    ⟨Set.univ, by simp only [univ_mem, empty_mul, empty_subset, and_self]⟩
    (fun _ _ huv ⟨T, hT, mem⟩ ↦ ⟨T, hT, (mul_subset_mul_right huv).trans mem⟩)
    fun U V ⟨T₁, hT₁, mem1⟩ ⟨T₂, hT₂, mem2⟩ ↦ ⟨T₁ ∩ T₂, inter_mem hT₁ hT₂, by
      rw [union_mul]
      exact union_subset (mul_subset_mul_left inter_subset_left |>.trans mem1)
        (mul_subset_mul_left inter_subset_right |>.trans mem2) ⟩
  intro x memW
  have : (x, 1) ∈ (fun p ↦ p.1 * p.2) ⁻¹' W := by simp [memW]
  rcases isOpen_prod_iff.mp (continuous_mul.isOpen_preimage W ho) x 1 this with
    ⟨U, V, Uopen, Vopen, xmemU, onememV, prodsub⟩
  have h6 : U * V ⊆ W := mul_subset_iff.mpr (fun _ hx _ hy ↦ prodsub (mk_mem_prod hx hy))
  exact ⟨U ∩ W, ⟨U, Uopen.mem_nhds xmemU, W, fun _ a ↦ a, rfl⟩,
    V, IsOpen.mem_nhds Vopen onememV, fun _ a ↦ h6 ((mul_subset_mul_right inter_subset_left) a)⟩

lemma compact_open_symmetric_tube {W : Set G} (hc : IsCompact W) (ho : IsOpen W) :
    ∃ T, IsTopologicalGroup.mulInvClosureNhd T W := by
  rcases compact_open_right_tube hc ho with ⟨S, Smemnhds, mulclose⟩
  rcases mem_nhds_iff.mp Smemnhds with ⟨U, UsubS, Uopen, onememU⟩
  use U ∩ U⁻¹
  constructor
  · simp [Uopen.mem_nhds onememU, inv_mem_nhds_one]
  · simp [inter_comm]
  · exact Uopen.inter Uopen.inv
  · exact fun a ha ↦ mulclose (mul_subset_mul_left UsubS (mul_subset_mul_left inter_subset_left ha))

theorem openSubgroup_inside_compact_open {W : Set G} (hc : IsCompact W) (ho : IsOpen W) (einW : 1 ∈ W) :
    ∃ H : OpenSubgroup G, (H : Set G) ⊆ W := by
  rcases compact_open_symmetric_tube hc ho with ⟨V, hV⟩
  let S : Subgroup G := {
    carrier := ⋃ n, V ^ (n + 1)
    mul_mem' := fun ha hb ↦ by
      rcases mem_iUnion.mp ha with ⟨k, hk⟩
      rcases mem_iUnion.mp hb with ⟨l, hl⟩
      apply mem_iUnion.mpr
      use k + 1 + l
      rw [add_assoc, pow_add]
      exact Set.mul_mem_mul hk hl
    one_mem' := by
      apply mem_iUnion.mpr
      use 0
      simp [mem_of_mem_nhds hV.nhds]
    inv_mem' := fun ha ↦ by
      rcases mem_iUnion.mp ha with ⟨k, hk⟩
      apply mem_iUnion.mpr
      use k
      rw [← hV.inv]
      simpa only [inv_pow, Set.mem_inv, inv_inv] using hk }
  have : IsOpen (⋃ n, V ^ (n + 1)) := by
    refine isOpen_iUnion (fun n ↦ ?_)
    rw [pow_succ]
    exact hV.isOpen.mul_left
  use ⟨S, this⟩
  have mulVpow (n : ℕ) : W * V ^ (n + 1) ⊆ W := by
    induction n with
    | zero => simp [hV.mul]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (Set.mul_subset_mul_right ih).trans hV.mul
  have (n : ℕ) : V ^ (n + 1) ⊆ W * V ^ (n + 1) := by
    intro x xin
    rw [Set.mem_mul]
    use 1, einW, x, xin
    rw [one_mul]
  apply iUnion_subset fun i _ a ↦ mulVpow i (this i a)


theorem compactOpenSet_of_compact_component {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] (x : X) (hc : IsCompact (connectedComponent x)) :
    ∃ A : Set X, IsCompact A ∧ IsOpen A ∧ x ∈ A := by
  obtain ⟨S,hS,hint,_⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  let y : S := ⟨x,interior_subset (hint mem_connectedComponent)⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let N := {s : Set S // IsClopen s ∧ y ∈ s}
  let : Nonempty N := ⟨⟨univ,isClopen_univ,mem_univ y⟩⟩
  have hd : Directed (· ≥ ·) (fun s : N => s.val) := by
    rintro ⟨a,ha,hy⟩ ⟨b,hb,hz⟩
    exact ⟨⟨a ∩ b,ha.inter hb,hy,hz⟩,inter_subset_left,inter_subset_right⟩
  let V : Set S := Subtype.val ⁻¹' interior S
  have hv : IsOpen V := isOpen_interior.preimage continuous_subtype_val
  have hn : ∀ z ∈ ⋂ s : N, s.val, V ∈ 𝓝 z := by
    intro z hz
    rw [← connectedComponent_eq_iInter_isClopen] at hz
    exact hv.mem_nhds (hint (continuous_subtype_val.mapsTo_connectedComponent y hz))
  obtain ⟨⟨B,hB,hy⟩,hBV⟩ := exists_subset_nhds_of_compactSpace hd (fun s : N => s.property.1.isClosed)
    (mem_nhdsSet_iff_forall.mpr hn)
  obtain ⟨O,hO,hOB⟩ := isOpen_induced_iff.mp hB.isOpen
  refine ⟨Subtype.val '' B,hB.isClosed.isCompact.image continuous_subtype_val,?_,⟨y,hy,rfl⟩⟩
  have he : Subtype.val '' B = O ∩ interior S := by
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨show z ∈ Subtype.val ⁻¹' O from hOB.symm ▸ hz,hBV hz⟩
    · rintro ⟨ht,hs⟩
      exact ⟨⟨t,interior_subset hs⟩,hOB ▸ ht,rfl⟩
  rw [he]
  exact hO.inter isOpen_interior

theorem openWindow_of_compact_identity_component {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    (hc : IsCompact (connectedComponent (1 : H))) : Nonempty (OpenWindows H) := by
  obtain ⟨A,hA,ho,h1⟩ := compactOpenSet_of_compact_component (1 : H) hc
  obtain ⟨U,hu⟩ := openSubgroup_inside_compact_open hA ho h1
  exact ⟨U.toSubgroup,hA.of_isClosed_subset U.isClosed hu,U.isOpen⟩
end Spriet
