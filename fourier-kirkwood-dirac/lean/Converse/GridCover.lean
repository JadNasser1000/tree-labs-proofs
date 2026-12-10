module
public import Converse.GridPackets
public import Converse.GridScores
@[expose] public section

noncomputable section
open scoped Classical
open Spriet.Eq12 Spriet.Compact12
namespace Spriet.Converse.Grid
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
private abbrev Labels (p q : ℕ) := (Bool × Bool) × ((ZMod p × ZMod q) × (ZMod p × ZMod q))
private def edge (t : EdgeTables (ZMod p) (ZMod q)) (z : Labels p q) : ℝ :=
  let a := z.2.1.1
  let b := z.2.1.2
  let c := z.2.2.1
  let d := z.2.2.2
  if z.1.1 then (if z.1.2 then t.cd c d else t.cb c b) else (if z.1.2 then t.ad a d else t.ab a b)

theorem separator_from_grid (t : EdgeTables (ZMod p) (ZMod q))
    (sign : ∀ H (s : Grid p q) η, 0 ≤ score t.weight (packetProjector H s η))
    (cover : ∀ a b c d, t.ab a b = 0 ∨ t.cb c b = 0 ∨ t.cd c d = 0 ∨ t.ad a d = 0)
    (good : 0 < t.ab 0 0) (mixed : t.ad 0 0 = 0) (row : ∀ b, b ≠ 0 → t.ab 0 b = 0) :
    HasFiniteSeparator (Grid p q) := by
  let I := {i : Labels p q // edge t i = 0}
  let z : I := ⟨((false,true),((0,0),(0,0))),mixed⟩
  let : Nonempty I := ⟨z⟩
  let H := fun i : I => axes p q i.val.1.1 i.val.1.2
  let a := fun i : I => point i.val.2.1.1 i.val.2.1.2
  let η := fun i : I => chi i.val.2.2.1 i.val.2.2.2
  let w := fun i : I => finitePacket (H i) (a i) (η i)
  let S := Submodule.span ℂ (Set.range w)
  have incl (i : I) : w i ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have span : finitePacket (axes p q false false) (point 0 0) 1 ∈ S := by
    apply row_span S
    · simpa only [w,H,a,η,z,chi_zero] using incl z
    · intro b hb
      let i : I := ⟨((false,false),((0,b),(0,0))),row b hb⟩
      simpa only [w,H,a,η,i,chi_zero] using incl i
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp span
  let K := 2 + ∑ i, ‖c i‖^2
  have nonneg : 0 ≤ ∑ i, ‖c i‖^2 := by positivity
  refine separator_of_packet_cover H a η (axes p q false false) (point 0 0) 1 (score t.weight) sign ?_ ?_ ?_ c hc.symm K ?_ ?_
  · intro i
    have h := axis_score t (H i) (i.val.1.1=true) (i.val.1.2=true)
      (axes_shape i.val.1.1 i.val.1.2) i.val.2.1.1 i.val.2.2.1 i.val.2.1.2 i.val.2.2.2
    apply h.trans
    have hz := i.property
    cases u : i.val.1.1 <;> cases v : i.val.1.2 <;> simpa [edge,u,v] using hz
  · rw [← chi_zero]
    simpa only [axis_score t _ _ _ (axes_shape false false),Bool.false_eq_true,ite_false] using good
  · intro x γ
    obtain ⟨c₀,d₀,rfl⟩ := all_characters γ
    obtain ⟨a₀,b₀⟩ := x
    have pick (u v : Bool) (h : edge t ((u,v),((a₀,b₀),(c₀,d₀))) = 0) :
        ∃ i, (a i)⁻¹ * (point a₀ b₀) ∈ H i ∧ chi c₀ d₀ * (η i)⁻¹ ∈ annihilator (H i) := by
      let i : I := ⟨((u,v),((a₀,b₀),(c₀,d₀))),h⟩
      exact ⟨i,by change (point a₀ b₀)⁻¹ * point a₀ b₀ ∈ _; simp,
        by change chi c₀ d₀ * (chi c₀ d₀)⁻¹ ∈ _; simp⟩
    rcases cover a₀ b₀ c₀ d₀ with h|h|h|h
    · exact pick false false h
    · exact pick true false h
    · exact pick true true h
    · exact pick false true h
  · dsimp [K]; linarith
  · dsimp [K]; linarith
end Spriet.Converse.Grid
