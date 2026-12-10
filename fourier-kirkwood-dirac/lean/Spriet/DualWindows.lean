module
public import Spriet.HaarVectors
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexConjugate Classical
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The annihilator inside the actual compact-open character group. -/
def dualWindow (U : Subgroup G) : Subgroup (G →ₜ* Circle) where
  carrier := {χ | ∀ u ∈ U, χ u = 1}
  one_mem' _ _ := rfl
  mul_mem' := by
    intro χ η hx hy u hu
    change χ u * η u = 1
    rw [hx u hu, hy u hu, one_mul]
  inv_mem' := by
    intro χ hx u hu
    change (χ u)⁻¹ = 1
    rw [hx u hu, inv_one]

omit [IsTopologicalGroup G] in
theorem dualWindow_isOpen (U : Subgroup G) (hc : IsCompact (U : Set G)) :
    IsOpen (dualWindow U : Set (G →ₜ* Circle)) := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc
  let ι : U →ₜ* G := ⟨U.subtype, continuous_subtype_val⟩
  let R := PontryaginDual.map ι
  have h : (dualWindow U : Set (G →ₜ* Circle)) = R ⁻¹' {1} := by
    ext χ
    change (∀ u ∈ U, χ u = 1) ↔ R χ = 1
    exact ⟨fun ht => PontryaginDual.ext fun u => ht u u.property,
      fun ht u hu => congrArg (fun ξ : PontryaginDual U => ξ ⟨u, hu⟩) ht⟩
  rw [h]
  exact (isOpen_discrete _).preimage R.continuous

theorem dualWindow_isCompact (U : Subgroup G) (ho : IsOpen (U : Set G)) :
    IsCompact (dualWindow U : Set (G →ₜ* Circle)) := by
  let : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology ho
  let π : G →ₜ* (G ⧸ U) := ⟨QuotientGroup.mk' U, QuotientGroup.continuous_mk⟩
  let R := PontryaginDual.map π
  have h : (dualWindow U : Set (G →ₜ* Circle)) = Set.range R := by
    ext χ
    constructor
    · intro hχ
      let η := QuotientGroup.lift U χ.toMonoidHom (show U ≤ χ.toMonoidHom.ker from fun _ h => hχ _ h)
      exact ⟨⟨η, continuous_of_discreteTopology⟩, PontryaginDual.ext (fun _ => rfl)⟩
    · rintro ⟨η, rfl⟩ u hu
      change η ((QuotientGroup.mk' U) u) = 1
      rw [show (QuotientGroup.mk' U) u = 1 from (QuotientGroup.eq_one_iff u).mpr hu, map_one]
  rw [h]
  exact isCompact_range R.continuous

/-- The annihilator of a compact-open window as a compact neighborhood of the identity. -/
def dualPositiveWindow (U : Subgroup G) (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G)) :
    PositiveCompacts (G →ₜ* Circle) :=
  ⟨⟨dualWindow U, dualWindow_isCompact U ho⟩, by
    change (interior (dualWindow U : Set (G →ₜ* Circle))).Nonempty
    rw [(dualWindow_isOpen U hc).interior_eq]
    exact ⟨1, (dualWindow U).one_mem⟩⟩

variable [LocallyCompactSpace G] [MeasurableSpace G]
variable [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]

/-- A compact-open subgroup in G calibrates a dual Haar measure by reciprocal mass. -/
def windowDualMeasure (m : Measure G) (U : Subgroup G) (hc : IsCompact (U : Set G))
    (ho : IsOpen (U : Set G)) : Measure (G →ₜ* Circle) := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  exact (m U)⁻¹ • Measure.haarMeasure (dualPositiveWindow U hc ho)

theorem windowDualMeasure_haar (m : Measure G) [m.IsHaarMeasure]
    (U : Subgroup G) (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G)) :
    (windowDualMeasure m U hc ho).IsHaarMeasure := by
  unfold windowDualMeasure
  apply Measure.IsHaarMeasure.smul
  · exact ENNReal.inv_ne_zero.mpr hc.measure_lt_top.ne
  · exact ENNReal.inv_ne_top.mpr (ho.measure_ne_zero m ⟨1, U.one_mem⟩)

theorem windowDualMeasure_mass (m : Measure G) [m.IsHaarMeasure]
    (U : Subgroup G) (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G)) :
    m U * windowDualMeasure m U hc ho (dualWindow U) = 1 := by
  unfold windowDualMeasure
  rw [smul_apply]
  change m U * ((m U)⁻¹ * _) = 1
  rw [show Measure.haarMeasure (dualPositiveWindow U hc ho) (dualWindow U) = 1 from
    Measure.haarMeasure_self (K₀ := dualPositiveWindow U hc ho), mul_one]
  exact ENNReal.mul_inv_cancel (ho.measure_ne_zero m ⟨1, U.one_mem⟩) hc.measure_lt_top.ne

omit [LocallyCompactSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
/-- The actual Fourier integral of each translated, modulated subgroup packet, including its phase. -/
theorem packet_fourier_integral [BorelSpace G] (m : Measure G) [m.IsHaarMeasure]
    (U : Subgroup G) (hU : MeasurableSet (U : Set G)) (a : G) (b χ : G →ₜ* Circle) :
    (∫ x, (if a⁻¹ * x ∈ U then (b x : ℂ) else 0) * conj (χ x : ℂ) ∂m) =
      if b * χ⁻¹ ∈ dualWindow U then
        (b a : ℂ) * conj (χ a : ℂ) * (m.real U : ℂ) else 0 := by
  let θ := b * χ⁻¹
  have e (x : G) : (θ x : ℂ) = (b x : ℂ) * conj (χ x : ℂ) :=
    congrArg ((b x : ℂ) * ·) (Circle.coe_inv_eq_conj (χ x))
  let f := fun x : G => (if a⁻¹ * x ∈ U then (b x : ℂ) else 0) * conj (χ x : ℂ)
  have ha (x : G) : f (a * x) = (θ a : ℂ) * (U : Set G).indicator (fun y => (θ y : ℂ)) x := by
    by_cases hx : x ∈ U
    · simp only [f, inv_mul_cancel_left, hx, ite_true, indicator_of_mem hx]
      exact (e (a*x)).symm.trans (congrArg (fun t : Circle => (t : ℂ)) (θ.map_mul a x))
    · simp [f, hx]
  change (∫ x, f x ∂m) = _
  rw [← integral_mul_left_eq_self f a]
  simp_rw [ha]
  rw [integral_const_mul]
  have ht : (∫ x, (U : Set G).indicator (fun y => (θ y : ℂ)) x ∂m) =
      if θ ∈ dualWindow U then (m.real U : ℂ) else 0 := subgroup_character_integral m U hU θ.toMonoidHom
  rw [ht]
  change (_ : ℂ) * (if θ ∈ dualWindow U then _ else _) = _
  rw [e]
  split_ifs <;> simp_all [θ]
end Spriet
