module
public import Eq12.FiniteBlock
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
@[expose] public section
noncomputable section
open Set
open scoped Pointwise Classical
namespace Spriet.Eq12

private theorem prime_subgroup {Q : Type*} [CommGroup Q] (A : Subgroup Q) [Finite A] (ha : A ≠ ⊥) :
    ∃ a : Q, a ∈ A ∧ (orderOf a).Prime := by
  obtain ⟨u,hu⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ha
  let n := orderOf u
  have hn : n ≠ 1 := fun h => hu (orderOf_eq_one_iff.mp h)
  have h0 : n ≠ 0 := (orderOf_pos u).ne'
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn
  let y := u^(n/p)
  refine ⟨A.subtype y, y.property, ?_⟩
  rw [orderOf_injective _ A.subtype_injective]
  exact (orderOf_pow_orderOf_div h0 (Nat.minFac_dvd n)).symm ▸ hp

/-- The denominator is the original intersection. The quotient is isomorphic to
a product of two cyclic groups of prime orders, with no distinctness premise. -/
theorem incomparable_prime_section {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (H K : Subgroup G)
    (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (kc : IsCompact (K : Set G)) (ko : IsOpen (K : Set G))
    (hk : ¬ H ≤ K) (kh : ¬ K ≤ H) :
    let N := H ⊓ K
    IsCompact (N : Set G) ∧ IsOpen (N : Set G) ∧
      ∃ W : Subgroup G, N ≤ W ∧ IsCompact (W : Set G) ∧ IsOpen (W : Set G) ∧
        ∃ a b : G ⧸ N, (orderOf a).Prime ∧ (orderOf b).Prime ∧
          Nonempty (Block N W ≃* (Subgroup.zpowers a × Subgroup.zpowers b)) := by
  intro N
  have nc : IsCompact (N : Set G) := hc.inter_right kc.isClosed
  have no : IsOpen (N : Set G) := ho.inter ko
  refine ⟨nc,no,?_⟩
  let π := QuotientGroup.mk' N
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hker : π.ker = N := QuotientGroup.ker_mk' N
  let : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology no
  let A := H.map π
  let B := K.map π
  have fa : Finite A := (isCompact_iff_finite.mp (hc.image (QuotientGroup.continuous_mk (N := N)))).to_subtype
  have fb : Finite B := (isCompact_iff_finite.mp (kc.image (QuotientGroup.continuous_mk (N := N)))).to_subtype
  have ha : A ≠ ⊥ := fun h => hk ((((Subgroup.map_eq_bot_iff H).mp h).trans hker.le).trans inf_le_right)
  have hb : B ≠ ⊥ := fun h => kh ((((Subgroup.map_eq_bot_iff K).mp h).trans hker.le).trans inf_le_left)
  obtain ⟨a,haA,hp⟩ := prime_subgroup A ha
  obtain ⟨b,hbB,hq⟩ := prime_subgroup B hb
  have ca : A.comap π = H := Subgroup.comap_map_eq_self (hker.le.trans inf_le_left)
  have cb : B.comap π = K := Subgroup.comap_map_eq_self (hker.le.trans inf_le_right)
  have hd : Disjoint A B := by
    apply disjoint_iff.mpr
    apply Subgroup.comap_injective hs
    rw [Subgroup.comap_inf,ca,cb,MonoidHom.comap_bot,hker]
  let P := Subgroup.zpowers a
  let Q := Subgroup.zpowers b
  have pa : P ≤ A := (Subgroup.zpowers_le).mpr haA
  have qb : Q ≤ B := (Subgroup.zpowers_le).mpr hbB
  let f : P × Q →* G ⧸ N :=
    { toFun := fun x => (x.1 : G ⧸ N) * x.2
      map_one' := one_mul _
      map_mul' := fun x y => by change (_ * _) * (_ * _) = (_ * _) * (_ * _); ac_rfl }
  have hf : Function.Injective f := Subgroup.mul_injective_of_disjoint (hd.mono pa qb)
  let W := f.range.comap π
  have nw : N ≤ W := hker ▸ Subgroup.ker_le_comap π f.range
  have wo : IsOpen (W : Set G) := Subgroup.isOpen_mono nw no
  have hsup : IsCompact ((H ⊔ K : Subgroup G) : Set G) := by
    have e : ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) :=
      Set.ext fun _ => Subgroup.mem_sup
    rw [e]
    exact hc.mul kc
  have leSup : W ≤ H ⊔ K := by
    have h : f.range ≤ (H ⊔ K).map π := by
      rintro _ ⟨⟨i,j⟩,rfl⟩
      exact ((H ⊔ K).map π).mul_mem (Subgroup.map_mono le_sup_left (pa i.property))
        (Subgroup.map_mono le_sup_right (qb j.property))
    have r := Subgroup.comap_mono (f := π) h
    rwa [Subgroup.comap_map_eq_self (hker.le.trans (inf_le_left.trans le_sup_left))] at r
  refine ⟨W,nw,hsup.of_isClosed_subset (W.isClosed_of_isOpen wo) leSup,wo,a,b,hp,hq,?_⟩
  let g : W →* f.range := (π.comp W.subtype).codRestrict f.range fun w => w.property
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := hs y.val
    exact ⟨⟨x,show π x ∈ f.range from hx ▸ y.property⟩,Subtype.ext hx⟩
  have ker : g.ker = N.subgroupOf W := by
    ext x
    change g x = 1 ↔ (x : G) ∈ N
    exact (Subtype.ext_iff (a1 := g x) (a2 := 1)).trans (QuotientGroup.eq_one_iff (N := N) (x : G))
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    ((QuotientGroup.quotientKerEquivOfSurjective g hg).trans (MonoidHom.ofInjective hf).symm)⟩
end Spriet.Eq12
