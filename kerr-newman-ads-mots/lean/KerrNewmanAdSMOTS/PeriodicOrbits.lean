module
public import KerrNewmanAdSMOTS.OrbitInterval
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Topology.Maps.Proper.Basic

/-! Hausdorff orbit spaces and height coordinates for a continuous periodic flow. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.PeriodicOrbits
open Set Function Topology Filter
open scoped Topology

structure Flow (X : Type*) [TopologicalSpace X] where
  act : ℝ → X → X
  identity : ∀ x, act 0 x=x
  add : ∀ t s x, act (t+s) x=act t (act s x)
  continuous : Continuous (fun z : ℝ × X => act z.1 z.2)
  periodic : ∀ x, Periodic (fun t => act t x) 1

namespace Flow
variable {X : Type*} [TopologicalSpace X] (F : Flow X)

def relation : Setoid X where
  r x y := ∃ t, F.act t x=y
  iseqv := {
    refl := fun x => ⟨0,F.identity x⟩
    symm := fun {x y} ⟨t,ht⟩ => ⟨-t, by rw [← ht,← F.add,neg_add_cancel,F.identity]⟩
    trans := fun {x y z} ⟨s,hs⟩ ⟨t,ht⟩ => ⟨t+s,by rw [F.add,hs,ht]⟩ }

abbrev Orbits := Quotient F.relation
def project : X → F.Orbits := Quotient.mk' (s:=F.relation)

theorem same_orbit {x y : X} : F.project x=F.project y ↔ ∃ t, F.act t x=y :=
  Quotient.eq

theorem open_projection : IsOpenMap F.project := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have eq : F.project ⁻¹' (F.project '' U)=⋃ t : ℝ, (F.act t) ⁻¹' U := by
    ext x
    simp only [mem_preimage,mem_image,mem_iUnion]
    constructor
    · rintro ⟨y,hy,eq⟩
      obtain ⟨t,rt⟩ := F.same_orbit.mp eq.symm
      exact ⟨t,rt.symm ▸ hy⟩
    · rintro ⟨t,ht⟩
      exact ⟨_,ht,(F.same_orbit.mpr ⟨t,rfl⟩).symm⟩
  change IsOpen (F.project ⁻¹' (F.project '' U))
  rw [eq]
  exact isOpen_iUnion (fun t => hU.preimage (F.continuous.comp (continuous_const.prodMk continuous_id)))

theorem hausdorff [T2Space X] : T2Space F.Orbits := by
  let I := Icc (0:ℝ) 1
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let S := {z : (X × X) × I | F.act z.2.val z.1.1=z.1.2}
  have closed : IsClosed S := isClosed_eq
    (F.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst.fst))
    continuous_fst.snd
  have eq : (Prod.map F.project F.project) ⁻¹' diagonal F.Orbits=Prod.fst '' S := by
    ext z
    change (F.project z.1=F.project z.2) ↔ _
    rw [F.same_orbit]
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨s,hs,eq⟩ := (F.periodic z.1).exists_mem_Ico₀ zero_lt_one t
      exact ⟨(z,⟨s,hs.1,hs.2.le⟩),eq.symm.trans ht,rfl⟩
    · rintro ⟨⟨z',s⟩,hs,rfl⟩
      exact ⟨s,hs⟩
  have proj : IsOpenQuotientMap F.project :=
    ⟨Quotient.mk'_surjective (s:=F.relation),continuous_quotient_mk',F.open_projection⟩
  rw [t2_iff_isClosed_diagonal,← (proj.prodMap proj).isQuotientMap.isClosed_preimage,eq]
  exact isClosedMap_fst_of_compactSpace _ closed

def height (H : X → ℝ) (hinv : ∀ t x, H (F.act t x)=H x) : F.Orbits → ℝ :=
  Quotient.lift H (fun x _ ⟨t,ht⟩ => ht ▸ (hinv t x).symm)

/-- A transverse patch in the original surface suffices for local injectivity
on the quotient. Its saturation is open because all time slices are homeomorphisms. -/
theorem local_height (H : X → ℝ) (hcont : Continuous H) (hopen : IsOpenMap H)
    (hinv : ∀ t x, H (F.act t x)=H x)
    (patch : ∀ x, ∃ U, IsOpen U ∧ x∈U ∧ ∀ y∈U, ∀ z∈U, H y=H z → ∃ t, F.act t y=z) :
    IsLocalHomeomorph (F.height H hinv) := by
  let h := F.height H hinv
  have hc : Continuous h := continuous_quot_lift _ hcont
  have ho : IsOpenMap h := by
    intro U hU
    have eq : H '' (F.project ⁻¹' U)=h '' U := by
      change (h ∘ F.project) '' (F.project ⁻¹' U)=_
      rw [image_comp,image_preimage_eq _ (show Surjective F.project from Quotient.mk'_surjective (s:=F.relation))]
    rw [← eq]
    exact hopen _ (hU.preimage continuous_quotient_mk')
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro q
  obtain ⟨x,rfl⟩ := Quotient.mk'_surjective (s:=F.relation) q
  obtain ⟨U,op,inside,localEq⟩ := patch x
  have oV := F.open_projection U op
  refine ⟨_,oV.mem_nhds ⟨x,inside,rfl⟩,.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (ho.comp oV.isOpenMap_subtype_val)⟩
  intro y z e
  obtain ⟨y,⟨a,ha,rfl⟩⟩ := y
  obtain ⟨z,⟨b,hb,rfl⟩⟩ := z
  exact Subtype.ext (F.same_orbit.mpr (localEq _ ha _ hb e))

theorem global_height [T2Space X] [PreconnectedSpace X] (H : X → ℝ)
    (hcont : Continuous H) (hopen : IsOpenMap H) (hinv : ∀ t x, H (F.act t x)=H x)
    (patch : ∀ x, ∃ U, IsOpen U ∧ x∈U ∧ ∀ y∈U, ∀ z∈U, H y=H z → ∃ t, F.act t y=z) :
    IsOpenEmbedding (F.height H hinv) ∧ IsOpen (range (F.height H hinv)) ∧
      OrdConnected (range (F.height H hinv)) := by
  let := F.hausdorff
  let : PreconnectedSpace F.Orbits := ⟨by
    have hs : Surjective F.project := Quotient.mk'_surjective (s:=F.relation)
    rw [← hs.range_eq]
    exact isPreconnected_range (show Continuous F.project from continuous_quotient_mk')⟩
  exact OrbitInterval.global_coordinate (F.local_height H hcont hopen hinv patch)

def moving : Set X := {x | ∃ t, F.act t x≠x}

theorem moving_open [T2Space X] : IsOpen F.moving := by
  have eq : F.moving=⋃ t : ℝ, {x | F.act t x≠x} := by ext x; simp [moving]
  rw [eq]; exact isOpen_iUnion (fun t => isOpen_ne_fun
    (F.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id)

theorem moving_invariant (t : ℝ) {x : X} (hx : x∈F.moving) : F.act t x∈F.moving := by
  obtain ⟨s,hs⟩ := hx
  refine ⟨s,fun e => hs ?_⟩
  have h := congrArg (F.act (-t)) e
  simpa only [← F.add,add_comm s t,neg_add_cancel_left,neg_add_cancel,F.identity] using h

def regularFlow : Flow F.moving where
  act t x := ⟨F.act t x,F.moving_invariant t x.property⟩
  identity x := Subtype.ext (F.identity x)
  add t s x := Subtype.ext (F.add t s x)
  periodic x t := Subtype.ext (F.periodic x t)
  continuous := (F.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem regular_height [T2Space X] (H : X → ℝ) (hcont : Continuous H)
    (hinv : ∀ t x, H (F.act t x)=H x)
    (patch : ∀ x∈F.moving, 𝓝 (H x) ≤ map H (𝓝 x) ∧
      ∃ U, IsOpen U ∧ x∈U ∧ ∀ y∈U, ∀ z∈U, H y=H z → ∃ t, F.act t y=z) :
    IsLocalHomeomorph (F.regularFlow.height (H ∘ Subtype.val) (fun t x => hinv t x)) := by
  refine F.regularFlow.local_height _ (hcont.comp continuous_subtype_val) ?_ (fun t x => hinv t x) ?_
  · exact isOpenMap_iff_nhds_le.mpr (fun x => by
      rw [← map_map,F.moving_open.isOpenEmbedding_subtypeVal.map_nhds_eq]
      exact (patch x x.property).1)
  · intro x
    obtain ⟨U,op,pt,eq⟩ := (patch x x.property).2
    refine ⟨Subtype.val ⁻¹' U,op.preimage continuous_subtype_val,pt,?_⟩
    intro y hy z hz e
    obtain ⟨t,et⟩ := eq y hy z hz e
    exact ⟨t,Subtype.ext et⟩

end Flow
end KerrNewmanAdSMOTS.PeriodicOrbits
