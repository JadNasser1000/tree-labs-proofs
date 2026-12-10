module
public import Spriet.Cover
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
open Set Filter MeasureTheory
open scoped Pointwise Topology Classical

namespace Spriet

/-- Divisibility extends the coordinate on the cyclic subgroup to a real additive character. -/
theorem real_hom_detects_infinite_order {Q : Type*} [CommGroup Q] (x : Q)
    (hx : ¬IsOfFinOrder x) : ∃ f : Additive Q →+ ℝ, f (Additive.ofMul x) = 1 := by
  let i : ℤ →+ Additive Q := zmultiplesHom (Additive Q) (Additive.ofMul x)
  have hi : Function.Injective i := by
    change Function.Injective (fun n : ℤ => x ^ n)
    exact injective_zpow_iff_not_isOfFinOrder.mpr hx
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    i hi (Int.castAddHom ℝ)
  refine ⟨f, ?_⟩
  simpa [i] using DFunLike.congr_fun hf (1 : ℤ)

/-- A real character detecting the displacement gives a connected path escaping its annihilator. -/
theorem eval_kernel_not_open_of_real_hom {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (g : G) (f : Additive G →+ ℝ) (hc : Continuous (fun x : G => f (Additive.ofMul x)))
    (hg : f (Additive.ofMul g) = 1) :
    ¬IsOpen {χ : G →ₜ* Circle | χ g = 1} := by
  intro hopen
  let path (t : ℝ) : G →ₜ* Circle :=
    { toFun := fun x => Circle.exp (t * f (Additive.ofMul x))
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_add, Circle.exp_add]
      continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul hc) }
  have hpath : Continuous path := by
    apply (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous_iff.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Circle.exp.continuous.comp (continuous_fst.mul (hc.comp continuous_snd))
  let fixed := {t : ℝ | path t g = 1}
  have ho : IsOpen fixed := hopen.preimage hpath
  have hclosed : IsClosed fixed := isClosed_eq ((continuous_eval_const g).comp hpath) continuous_const
  have hall : fixed = univ := (show IsClopen fixed from ⟨hclosed, ho⟩).eq_univ ⟨0, by change Circle.exp (0 * _) = 1; simp⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (-1)
  have hbad : t ∈ fixed := hall ▸ mem_univ t
  change Circle.exp (t * f (Additive.ofMul g)) = 1 at hbad
  rw [hg, mul_one, ht] at hbad
  have hz := congrArg (fun z : Circle => (z : ℂ)) hbad
  norm_num at hz

/-- Each fiber of the quotient by a compact subgroup is a compact translate. -/
theorem compact_quotient_fiber {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hc : IsCompact (K : Set G)) (q : G ⧸ K) :
    IsCompact ((QuotientGroup.mk' K) ⁻¹' {q}) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  have he : (QuotientGroup.mk' K) ⁻¹' {QuotientGroup.mk a} =
      (fun k : G => a * k) '' (K : Set G) := by
    ext y
    constructor
    · intro hy
      have hq : (QuotientGroup.mk a : G ⧸ K) = QuotientGroup.mk y :=
        (show QuotientGroup.mk y = (QuotientGroup.mk a : G ⧸ K) from hy).symm
      exact ⟨a⁻¹ * y, (QuotientGroup.eq).mp hq, mul_inv_cancel_left _ _⟩
    · rintro ⟨k, hk, rfl⟩
      change (QuotientGroup.mk' K) (a * k) = (QuotientGroup.mk' K) a
      have hk1 : (QuotientGroup.mk' K) k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
      rw [map_mul, hk1, mul_one]
  rw [he]
  exact hc.image (continuous_const.mul continuous_id)

/-- A torsion displacement modulo a compact open belongs to a compact open subgroup. -/
theorem compact_open_of_finite_order_modulo {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
    (g : G) (hfin : IsOfFinOrder (QuotientGroup.mk' K g)) :
    ∃ V : Subgroup G, IsCompact (V : Set G) ∧ IsOpen (V : Set G) ∧ g ∈ V := by
  let : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology ho
  let π := QuotientGroup.mk' K
  let H := Subgroup.zpowers (π g)
  let : Finite H := Nat.finite_of_card_ne_zero
    (by rw [Nat.card_zpowers]; exact orderOf_ne_zero_iff.mpr hfin)
  refine ⟨H.comap π, ?_, (isOpen_discrete (H : Set (G ⧸ K))).preimage
    QuotientGroup.continuous_mk, Subgroup.mem_zpowers _⟩
  have he : (H.comap π : Set G) = ⋃ q : H, π ⁻¹' {q.val} := by
    ext y
    exact ⟨fun hy => mem_iUnion.mpr ⟨⟨π y, hy⟩, rfl⟩, fun hy => by
      obtain ⟨q, hq⟩ := mem_iUnion.mp hy
      change π y ∈ H
      rw [show π y = q.val from hq]
      exact q.property⟩
  rw [he]
  exact isCompact_iUnion fun q => compact_quotient_fiber K hc q.val

/-- A positive-mass vertical incidence fiber forces compact displacement relative to
any fixed compact open. An algebraic real character of the discrete quotient detects a
non-torsion displacement, yielding a connected path of dual characters through the identity. -/
theorem vertical_incidence_compact {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (ν : Measure (G →ₜ* Circle)) [ν.IsHaarMeasure] (K : Subgroup G)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) (g : G)
    (hp : 0 < ν {χ | χ g = 1}) :
    ∃ V : Subgroup G, IsCompact (V : Set G) ∧ IsOpen (V : Set G) ∧ g ∈ V := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let evalHom : (G →ₜ* Circle) →* Circle :=
    { toFun := fun χ => χ g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hkc : IsClosed (evalHom.ker : Set (G →ₜ* Circle)) :=
    isClosed_eq (continuous_eval_const g) continuous_const
  have hko := subgroup_isOpen_of_haar_pos ν evalHom.ker hkc.measurableSet hp
  apply compact_open_of_finite_order_modulo K hc ho g
  by_contra h
  let : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology ho
  obtain ⟨f, hf⟩ := real_hom_detects_infinite_order (QuotientGroup.mk' K g) h
  let m := f.comp (QuotientGroup.mk' K).toAdditive
  have hm : Continuous (fun x : G => m (Additive.ofMul x)) :=
    (continuous_of_discreteTopology : Continuous (fun q : G ⧸ K => f (Additive.ofMul q))).comp
      QuotientGroup.continuous_mk
  exact eval_kernel_not_open_of_real_hom g m hm hf hko

/-- For every SCLCA group admitting one compact open subgroup, the incidence set agrees
modulo product Haar-null sets with the union of the subgroup annihilator rectangles. -/
theorem ae_incidence_iff_rectangle {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure (G →ₜ* Circle)) [ν.IsHaarMeasure]
    (K : Subgroup G) (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    ∀ᵐ z ∂μ.prod ν, z.2 z.1 = 1 ↔
      ∃ U : Subgroup G, IsCompact (U : Set G) ∧ IsOpen (U : Set G) ∧ z.1 ∈ U ∧
        ∀ u ∈ U, z.2 u = 1 := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  filter_upwards [ae_incidence_rectangle_of_vertical_null μ ν
    (vertical_incidence_compact ν K hc ho)] with z hz
  exact ⟨hz, fun ⟨_, _, _, hg, hχ⟩ => hχ _ hg⟩

end Spriet
