module
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.PontryaginDual

@[expose] public section
noncomputable section
open Set
namespace Spriet
/-- Finite abelian quotients have enough circle-valued homomorphisms. -/
theorem finite_circle_detects {Q : Type*} [CommGroup Q] [Finite Q] (q : Q) (hq : q ≠ 1) :
    ∃ χ : Q →* Circle, χ q ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := Additive.ofMul q)).mpr hq
  let χ := AddChar.circleEquivComplex.symm ψ
  refine ⟨χ.toMonoidHom, ?_⟩
  intro hh
  apply hψ
  have he := congrArg (fun f : AddChar (Additive Q) ℂ => f (Additive.ofMul q))
    (AddChar.circleEquivComplex.apply_symm_apply ψ)
  change (χ.toMonoidHom q : ℂ) = ψ (Additive.ofMul q) at he
  exact he.symm.trans (congrArg (fun z : Circle => (z : ℂ)) hh)

/-- In a profinite abelian group, finite quotients yield a separating continuous character. -/
theorem profinite_characters_separate {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (x y : G) (hxy : x ≠ y) : ∃ χ : G →ₜ* Circle, χ x ≠ χ y := by
  let d := x / y
  have hd : d ≠ 1 := div_ne_one.mpr hxy
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := d)) (by simpa using hd.symm)
  let Q := G ⧸ N.toSubgroup
  let : DiscreteTopology Q := QuotientGroup.discreteTopology N.isOpen
  let : Finite Q := finite_of_compact_of_discrete
  let π := QuotientGroup.mk' N.toSubgroup
  have hq : π d ≠ 1 := by
    intro he
    have hm := (QuotientGroup.eq_one_iff d).mp he
    exact hN hm rfl
  obtain ⟨η, hη⟩ := finite_circle_detects (π d) hq
  let χ : G →ₜ* Circle :=
    { toMonoidHom := η.comp π
      continuous_toFun := (continuous_of_discreteTopology (f := η)).comp QuotientGroup.continuous_mk }
  refine ⟨χ, fun he => hη ?_⟩
  change χ (x / y) = 1
  exact (map_div χ x y).trans (div_eq_one.mpr he)
end Spriet
