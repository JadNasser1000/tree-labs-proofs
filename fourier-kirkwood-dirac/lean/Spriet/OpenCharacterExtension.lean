module
public import Spriet.DualWindows
public import Spriet.ProfiniteSeparation
public import Spriet.Vertical
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section
noncomputable section
open Set
namespace Spriet

/-- Every algebraic circle character extends from any subgroup of an abelian group. -/
theorem extend_circle_hom {G : Type*} [CommGroup G] (U : Subgroup G) (χ : U →* Circle) :
    ∃ η : G →* Circle, ∀ u : U, η u = χ u := by
  let : DivisibleBy (Additive Circle) ℤ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn z
    let : NeZero n := ⟨hn⟩
    exact (Circle.isQuotientCoveringMap_zpow n).surjective z)
  obtain ⟨f, he⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    (MonoidHom.toAdditive U.subtype) U.subtype_injective (MonoidHom.toAdditive χ)
  exact ⟨MonoidHom.toAdditive.symm f, fun u => DFunLike.congr_fun he (Additive.ofMul u)⟩

/-- On an open subgroup the algebraic extension is automatically continuous. -/
theorem extend_open_character {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (ho : IsOpen (U : Set G)) (χ : U →ₜ* Circle) :
    ∃ η : G →ₜ* Circle, ∀ u : U, η u = χ u := by
  obtain ⟨f, hf⟩ := extend_circle_hom U χ.toMonoidHom
  have hcont : ContinuousOn f (U : Set G) := continuousOn_iff_continuous_domRestrict.mpr (by
    change Continuous (fun u : U => f u)
    exact (funext hf) ▸ χ.continuous)
  exact ⟨⟨f, continuous_of_continuousAt_one f
    ((hcont 1 U.one_mem).continuousAt (ho.mem_nhds U.one_mem))⟩, hf⟩

/-- Abstract abelian groups have enough algebraic circle characters to detect a given element. -/
theorem algebraic_circle_detects {G : Type*} [CommGroup G] (g : G) (hg : g ≠ 1) :
    ∃ χ : G →* Circle, χ g ≠ 1 := by
  by_cases ht : IsOfFinOrder g
  · let Z := Subgroup.zpowers g
    let : Finite Z := ht.finite_zpowers
    let z : Z := ⟨g, Subgroup.mem_zpowers g⟩
    have hz : z ≠ 1 := fun he => hg (congrArg Subtype.val he)
    obtain ⟨χ, hχ⟩ := finite_circle_detects z hz
    obtain ⟨η, he⟩ := extend_circle_hom Z χ
    exact ⟨η, fun h => hχ ((he z).symm.trans h)⟩
  · obtain ⟨f, h₁⟩ := real_hom_detects_infinite_order g ht
    obtain ⟨t, ht'⟩ := Circle.exp_surjective (-1)
    let χ : G →* Circle :=
      { toFun := fun x => Circle.exp (t * f (Additive.ofMul x))
        map_one' := by simp
        map_mul' := fun _ _ => by simp [mul_add, Circle.exp_add] }
    refine ⟨χ, fun h => ?_⟩
    change Circle.exp (t * f (Additive.ofMul g)) = 1 at h
    rw [h₁, mul_one, ht'] at h
    have hz := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at hz

/-- Exact double annihilation for open subgroups, proved on the actual character group. -/
theorem open_double_annihilator {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (ho : IsOpen (U : Set G)) (x : G) :
    (∀ χ ∈ dualWindow U, χ x = 1) ↔ x ∈ U := by
  refine ⟨?_, fun hx _ hχ => hχ _ hx⟩
  intro hall
  by_contra hn
  let : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology ho
  let π := QuotientGroup.mk' U
  have hq : π x ≠ 1 := fun h => hn ((QuotientGroup.eq_one_iff x).mp h)
  obtain ⟨θ, ht⟩ := algebraic_circle_detects (π x) hq
  let χ : G →ₜ* Circle :=
    ⟨θ.comp π, (continuous_of_discreteTopology (f := θ)).comp QuotientGroup.continuous_mk⟩
  apply ht (hall χ ?_)
  intro u hu
  change θ (π u) = 1
  rw [show π u = 1 from (QuotientGroup.eq_one_iff u).mpr hu, map_one]

end Spriet
