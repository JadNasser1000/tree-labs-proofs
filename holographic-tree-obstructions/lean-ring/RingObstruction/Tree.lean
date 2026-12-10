module

public import RingObstruction.Imports

/-!
# Integer potentials on a tree (the graph-theoretic part of step 4)

On a tree, any assignment of integers to ordered adjacent pairs is, edge by edge and in one of
the two directions, the difference of a vertex potential: sum the assignment along the unique
path from a root.
-/

@[expose] public section

namespace RingObs

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Sum of `δ` over the darts of a walk. -/
def wsum (δ : V → V → ℤ) {a b : V} (p : G.Walk a b) : ℤ :=
  (p.darts.map fun d => δ d.fst d.snd).sum

theorem wsum_append (δ : V → V → ℤ) {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    wsum δ (p.append q) = wsum δ p + wsum δ q := by
  simp [wsum, Walk.darts_append]

theorem wsum_edge (δ : V → V → ℤ) {a b : V} (h : G.Adj a b) :
    wsum δ (Walk.cons h Walk.nil) = δ a b := by
  simp [wsum]

theorem tree_potential (hG : G.IsTree) (δ : V → V → ℤ) :
    ∃ L : V → ℤ, ∀ u v, G.Adj u v → L v - L u = δ u v ∨ L u - L v = δ v u := by
  classical
  obtain ⟨r⟩ := hG.connected.nonempty
  have hex := fun v => hG.existsUnique_path r v
  have hpth : ∀ v, ((hex v).choose).IsPath := fun v => (hex v).choose_spec.1
  have huniq : ∀ v (q : G.Walk r v), q.IsPath → q = (hex v).choose :=
    fun v q hq => (hex v).choose_spec.2 q hq
  refine ⟨fun v => wsum δ (hex v).choose, fun u v huv => ?_⟩
  by_cases hv : v ∈ ((hex u).choose).support
  · right
    have hspec := ((hex u).choose).take_spec hv
    have e1 : ((hex u).choose).takeUntil v hv = (hex v).choose :=
      huniq v _ ((hpth u).takeUntil hv)
    have e2 : ((hex u).choose).dropUntil v hv = Walk.cons huv.symm Walk.nil := by
      have := (hG.isAcyclic.subsingleton_path v u).elim ⟨_, (hpth u).dropUntil hv⟩
        ⟨Walk.cons huv.symm Walk.nil, Walk.IsPath.of_adj huv.symm⟩
      exact congrArg Subtype.val this
    have e3 : wsum δ (hex u).choose = wsum δ (hex v).choose + δ v u := by
      rw [← wsum_edge (G := G) δ huv.symm, ← e1, ← e2, ← wsum_append, hspec]
    show wsum δ (hex u).choose - wsum δ (hex v).choose = δ v u
    omega
  · left
    have e1 : ((hex u).choose).concat huv = (hex v).choose :=
      huniq v _ ((hpth u).concat hv huv)
    have e3 : wsum δ (hex v).choose = wsum δ (hex u).choose + δ u v := by
      rw [← e1, Walk.concat_eq_append, wsum_append, wsum_edge]
    show wsum δ (hex v).choose - wsum δ (hex u).choose = δ u v
    omega

theorem conn_induct (hc : G.Connected) (p : V → Prop) (r : V) (hr : p r)
    (hstep : ∀ u v, G.Adj u v → p u → p v) : ∀ v, p v := by
  intro v
  obtain ⟨q⟩ := hc.preconnected r v
  induction q with
  | nil => exact hr
  | cons h _ ih => exact ih (hstep _ _ h hr)

end RingObs
