module
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-! A real-valued local coordinate on a connected Hausdorff space is a
global coordinate onto an open interval. This applies to the regular
orbit space once the Hamiltonian is shown to be a local coordinate there. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.OrbitInterval
open Set Filter Topology
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → ℝ}

private structure Section (f : X → ℝ) where
  domain : Set ℝ
  op : IsOpen domain
  connected : IsPreconnected domain
  lift : ℝ → X
  cont : ContinuousOn lift domain
  inv : ∀ t ∈ domain, f (lift t)=t

private def joined (f : X → ℝ) (x y : X) :=
  ∃ s : Section f, f x∈s.domain ∧ s.lift (f x)=x ∧ f y∈s.domain ∧ s.lift (f y)=y

private theorem glue (hf : IsLocalHomeomorph f) {x y z : X}
    (left : joined f x y) (right : joined f y z) : joined f x z := by
  classical
  obtain ⟨a,ax,hx,ay,hy⟩ := left
  obtain ⟨b,by',ky,bz,kz⟩ := right
  have ac := isPreconnected_iff_ordConnected.mp a.connected
  have bc := isPreconnected_iff_ordConnected.mp b.connected
  have eq := (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective
    (isPreconnected_iff_ordConnected.mpr (ac.inter bc)) (a.cont.mono inter_subset_left)
    (b.cont.mono inter_subset_right)
    (fun t h => (a.inv t h.1).trans (b.inv t h.2).symm) (show f y∈a.domain∩b.domain from ⟨ay,by'⟩)
    (hy.trans ky.symm)
  let l (t : ℝ) := if t∈a.domain then a.lift t else b.lift t
  have ha : EqOn l a.lift a.domain := fun t ht => ite_eq_left ht
  have hb : EqOn l b.lift b.domain := by
    intro t ht; by_cases h : t∈a.domain
    · exact (ite_eq_left h).trans (eq ⟨h,ht⟩)
    · exact ite_eq_right h
  let c : Section f := {
    domain := a.domain∪b.domain, op := a.op.union b.op
    connected := IsPreconnected.union (f y) ay by' a.connected b.connected, lift := l
    cont := (continuousOn_union_iff_of_isOpen a.op b.op).mpr ⟨a.cont.congr ha,b.cont.congr hb⟩
    inv := fun t ht => by
      rcases ht with h|h
      · rw [ha h]; exact a.inv _ h
      · rw [hb h]; exact b.inv _ h }
  exact ⟨c,Or.inl ax,(ha ax).trans hx,Or.inr bz,(hb bz).trans kz⟩

omit [T2Space X] in
private theorem near (hf : IsLocalHomeomorph f) (x : X) : ∀ᶠ y in 𝓝 x, joined f x y := by
  obtain ⟨e,hx,ef⟩ := hf x
  obtain ⟨a,b,center,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (e.open_target.mem_nhds (e.map_source hx))
  let s : Section f := { domain := Ioo a b, op := isOpen_Ioo, connected := isPreconnected_Ioo
                         lift := e.symm, cont := e.continuousOn_symm.mono sub
                         inv := fun t ht => by rw [ef]; exact e.right_inv (sub ht) }
  have n := hf.continuous.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds (ef.symm ▸ center : f x∈Ioo a b))
  filter_upwards [n,e.open_source.mem_nhds hx] with y hy hs
  exact ⟨s,ef.symm ▸ center,by change e.symm (f x)=x; rw [ef]; exact e.left_inv hx,hy,by change e.symm (f y)=y; rw [ef]; exact e.left_inv hs⟩

theorem global_coordinate [PreconnectedSpace X] (hf : IsLocalHomeomorph f) :
    IsOpenEmbedding f ∧ IsOpen (range f) ∧ OrdConnected (range f) := by
  have connected (x y : X) : joined f x y := by
    let U := {z | joined f x z}
    have op : IsOpen U := isOpen_iff_mem_nhds.mpr (fun z hz => (near hf z).mono (fun _ => glue hf hz))
    have neg : IsOpen Uᶜ := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz; filter_upwards [near hf z] with p zp
      rintro xp; apply hz
      obtain ⟨s,az,ez,ap,ep⟩ := zp
      exact glue hf xp ⟨s,ap,ep,az,ez⟩
    have h : U=univ := (show IsClopen U from ⟨isOpen_compl_iff.mp neg,op⟩).eq_univ ⟨x,(near hf x).self_of_nhds⟩
    exact (show y∈U by rw [h]; trivial)
  have inj : Function.Injective f := by
    intro x y eq
    obtain ⟨s,_,a,_,b⟩ := connected x y
    exact a.symm.trans ((congrArg s.lift eq).trans b)
  exact ⟨hf.isOpenEmbedding_of_injective inj,(hf.isOpenEmbedding_of_injective inj).isOpen_range,
    isPreconnected_iff_ordConnected.mp (isPreconnected_range hf.continuous)⟩
end KerrNewmanAdSMOTS.OrbitInterval
