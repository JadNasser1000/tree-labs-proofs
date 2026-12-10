module
public import Moore.Geometry
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace Moore

def bits (m : Mask) (i : Block) := m.val.testBit i
def pack (v : Block → Bool) : Mask :=
  Fin.ofNat 128 (∑ i : Block, if v i then 2^i.val else 0)

theorem pack_bits : ∀ m, pack (bits m) = m := by decide +kernel

theorem bits_pack (v : Block → Bool) : bits (pack v) = v := by
  have bij := (Fintype.bijective_iff_injective_and_card bits).2
    ⟨Function.LeftInverse.injective pack_bits, by simp [Mask,Block]⟩
  obtain ⟨m,rfl⟩ := bij.surjective v
  rw [pack_bits]

abbrev Vertex := Sum Site Site
/-- Independent sets in the ordinary graph-theoretic sense on a disjoint
union of point and line vertices. Each edge is incident to one of each. -/
def IndependentSet (r : Incidence) (S : Set Vertex) : Prop :=
  ∀ p l, Inc r p l → Sum.inl p ∈ S → Sum.inr l ∉ S

def occupied (s : Layer → Choice) : Set Vertex :=
  {v | match v with
       | .inl (i,t) => bits (s t).1 i = true
       | .inr (j,t) => bits (s t).2 j = true}

theorem independent_iff (r : Incidence) (s : Layer → Choice) :
    Independent r s ↔ IndependentSet r (occupied s) := by
  constructor
  · intro h ⟨i,t⟩ ⟨j,u⟩ he hp hl
    have hh := h t i j (u-t) he hp
    rw [add_comm t, sub_add_cancel] at hh
    exact hh hl
  · intro h t i j d hd hp
    apply h (i,t) (j,t+d) _ hp
    simpa [Inc] using hd

noncomputable def setEquiv (r : Incidence) :
    Config r ≃ {S : Set Vertex // IndependentSet r S} := by
  classical
  let encode (S : Set Vertex) (t : Layer) : Choice :=
    (pack fun i => decide (Sum.inl (i,t) ∈ S), pack fun j => decide (Sum.inr (j,t) ∈ S))
  have decode (S : Set Vertex) : occupied (encode S) = S := by
    ext v
    rcases v with ⟨i,t⟩ | ⟨j,t⟩
    · change bits (pack _) i = true ↔ _
      rw [bits_pack]; simp
    · change bits (pack _) j = true ↔ _
      rw [bits_pack]; simp
  refine ⟨fun s => ⟨occupied s.val, (independent_iff r _).1 s.property⟩,
    fun S => ⟨encode S.val, (independent_iff r _).2 (by rw [decode]; exact S.property)⟩, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    funext t
    apply Prod.ext
    · change pack (fun i => decide (Sum.inl (i,t) ∈ occupied s.val)) = _
      rw [← pack_bits (s.val t).1]
      apply congrArg pack
      funext i
      cases he : bits (s.val t).1 i <;> simp [occupied, he]
    · change pack (fun j => decide (Sum.inr (j,t) ∈ occupied s.val)) = _
      rw [← pack_bits (s.val t).2]
      apply congrArg pack
      funext j
      cases he : bits (s.val t).2 j <;> simp [occupied, he]
  · intro S
    exact Subtype.ext (decode S.val)

end Moore
