module
public import Moore.Planes
@[expose] public section
namespace Moore

def fiber (r : Incidence) (a : Mask) :=
  (Finset.univ.filter (fun b => Small r (a,b))).card

theorem small_count (r : Incidence) :
    Nat.card {p // Small r p} = ∑ a : Mask, fiber r a := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b => Small r (a,b))),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun a _ => Fintype.card_subtype (fun b => Small r (a,b))

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem singer_fixed : Nat.card {p // Small singer p} = 255 := by
  rw [small_count]
  decide +kernel

theorem hughes_fixed : Nat.card {p // Small hughes p} = 279 := by
  rw [small_count]
  decide +kernel

theorem counts_differ : Nat.card (Config singer) ≠ Nat.card (Config hughes) := by
  have a := count_modEq singer
  have b := count_modEq hughes
  rw [singer_fixed] at a
  rw [hughes_fixed] at b
  intro eq
  rw [eq] at a
  exact (by decide : ¬ Nat.ModEq 13 255 279) (a.symm.trans b)

end Moore
