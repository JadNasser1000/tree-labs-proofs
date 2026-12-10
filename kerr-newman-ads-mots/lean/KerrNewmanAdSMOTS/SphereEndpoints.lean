module
public import KerrNewmanAdSMOTS.SphereRigidity

/-! The intrinsic height separates every pair of distinct orbits, including
the two collapsed endpoint orbits. No alignment of the original charts with
the axis is assumed. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits.SmoothCircle
open Filter Set Topology Function AxialSphere RotationAtlas SpherePotential
open PoleTensors (Plane)
open scoped Topology
variable (A : SmoothCircle) (active : ∃ t x, A.act t x≠x)
  {H : Sphere → ℝ} (h : A.Potential H)

include active in
theorem regular_dense : Dense A.flow.moving := by
  have e : IsOpenEmbedding north := CircleIsometry.open_chart 1 (by norm_num)
  have count := (A.finite_axes active).countable.preimage e.injective
  have dense : Dense (north ⁻¹' A.flow.moving) := by simpa using count.dense_compl ℝ
  exact north_dense.dense_of_mapsTo e.continuous dense (fun _ hx => hx)

private theorem connected_neighbourhood (x : Sphere) {W : Set Sphere} (nb : W∈𝓝 x) :
    ∃ U, IsOpen U ∧ x∈U ∧ U⊆W ∧ IsPreconnected U := by
  have inChart (a : ℝ) (ha : a^2=1) (p : Plane) (rep : embed a ha p=x) :
      ∃ U, IsOpen U ∧ x∈U ∧ U⊆W ∧ IsPreconnected U := by
    have e := CircleIsometry.open_chart a ha
    obtain ⟨r,pos,inside⟩ := Metric.mem_nhds_iff.mp
      (e.continuous.tendsto p (rep.symm ▸ nb) : embed a ha ⁻¹' W∈𝓝 p)
    exact ⟨embed a ha '' Metric.ball p r,e.isOpenMap _ Metric.isOpen_ball,
      ⟨_,Metric.mem_ball_self pos,rep⟩,image_subset_iff.mpr inside,
      (convex_ball p r).isPreconnected.image _ e.continuous.continuousOn⟩
  rcases covers x with n|s
  · exact inChart 1 (by norm_num) _ (right_inv 1 (by norm_num) x n)
  · exact inChart (-1) (by norm_num) _ (right_inv (-1) (by norm_num) x s)

include active h

private theorem regular_equal {x y : A.flow.moving} (eq : H x=H y) :
    A.flow.project x=A.flow.project y := by
  obtain ⟨t,ht⟩ := A.flow.regularFlow.same_orbit.mp ((A.global_coordinate active h).1.injective
    (a₁:=A.flow.regularFlow.project x) (a₂:=A.flow.regularFlow.project y) eq)
  exact A.flow.same_orbit.mpr ⟨t,congrArg Subtype.val ht⟩

/-- At a regular value the full level set is a single orbit. Density and
Hausdorff separation exclude an additional fixed point at the same height. -/
theorem orbit_at_regular_value {x y : Sphere} (hy : y∈A.flow.moving) (eq : H x=H y) :
    A.flow.project x=A.flow.project y := by
  let := A.flow.hausdorff
  by_contra ne
  obtain ⟨U,V,ou,ov,xu,yv,sep⟩ := t2_separation ne
  let i (p : A.flow.moving) := A.flow.project p.val
  have ci : Continuous i := continuous_quotient_mk'.comp continuous_subtype_val
  let g (p : A.flow.moving) := H p
  have op : IsOpenMap g := (A.local_coordinate h).isOpenMap.comp A.flow.regularFlow.open_projection
  have img := op _ (ov.preimage ci)
  have near : H ⁻¹' (g '' (i ⁻¹' V))∈𝓝 x := h.1.continuousAt.preimage_mem_nhds
    (img.mem_nhds (eq.symm ▸ (show H y∈g '' (i ⁻¹' V) from ⟨⟨y,hy⟩,yv,rfl⟩)))
  have fr := mem_closure_iff_frequently.mp (A.regular_dense active x)
  obtain ⟨z,⟨reg,zu⟩,⟨w,hw,eqw⟩⟩ := ((fr.and_eventually
    ((ou.preimage (show Continuous A.flow.project from continuous_quotient_mk')).mem_nhds xu)).and_eventually near).exists
  have same := A.regular_equal active h (x:=⟨z,reg⟩) (y:=w) eqw.symm
  exact Set.disjoint_left.mp sep zu (same ▸ hw)

/-- Equality of the intrinsic heights is equivalent to belonging to the same
orbit on the whole sphere. -/
theorem orbit_iff_height (x y : Sphere) : (∃ t, A.act t x=y) ↔ H x=H y := by
  constructor
  · rintro ⟨t,rfl⟩; exact (h.2.2.2 t x).symm
  intro eq
  apply A.flow.same_orbit.mp
  let := A.flow.hausdorff
  by_contra ne
  let R := H '' A.flow.moving
  have outside : H x∉R := by
    rintro ⟨z,hz,ez⟩
    exact ne ((A.orbit_at_regular_value active h hz ez.symm).trans
      (A.orbit_at_regular_value active h hz (eq.symm.trans ez.symm)).symm)
  obtain ⟨U,V,ou,ov,xu,yv,sep⟩ := t2_separation ne
  have pc : Continuous A.flow.project := continuous_quotient_mk'
  obtain ⟨D,od,xd,du,cd⟩ := connected_neighbourhood x ((ou.preimage pc).mem_nhds xu)
  obtain ⟨E,oe,ye,ev,ce⟩ := connected_neighbourhood y ((ov.preimage pc).mem_nhds yv)
  obtain ⟨u,hu,ur⟩ := (A.regular_dense active).inter_open_nonempty D od ⟨x,xd⟩
  obtain ⟨v,hv,vr⟩ := (A.regular_dense active).inter_open_nonempty E oe ⟨y,ye⟩
  have ru : H u∈R := ⟨u,ur,rfl⟩
  have rv : H v∈R := ⟨v,vr,rfl⟩
  have interval := (A.global_coordinate active h).2.2
  have dv := (cd.image H h.1.continuousOn).ordConnected.uIcc_subset (show H x∈H '' D from ⟨x,xd,rfl⟩)
    (show H u∈H '' D from ⟨u,hu,rfl⟩)
  have ev' := (ce.image H h.1.continuousOn).ordConnected.uIcc_subset (show H x∈H '' E from ⟨y,ye,eq.symm⟩)
    (show H v∈H '' E from ⟨v,hv,rfl⟩)
  have excluded : H x∉uIcc (H u) (H v) := fun hx => outside ((interval.uIcc_subset ru rv) hx)
  have choose : H u∈uIcc (H x) (H v) ∨ H v∈uIcc (H x) (H u) := by
    rcases le_total (H u) (H v) with uv|vu
    · by_cases xu : H x ≤ H u
      · exact .inl (mem_uIcc_of_le xu uv)
      · have vx : H v ≤ H x := le_of_not_gt (fun xv => excluded (mem_uIcc_of_le (le_of_not_ge xu) xv.le))
        exact .inr (mem_uIcc_of_ge uv vx)
    · by_cases xv : H x ≤ H v
      · exact .inr (mem_uIcc_of_le xv vu)
      · have ux : H u ≤ H x := le_of_not_gt (fun xu => excluded (mem_uIcc_of_ge (le_of_not_ge xv) xu.le))
        exact .inl (mem_uIcc_of_ge vu ux)
  rcases choose with left|right
  · obtain ⟨w,hw,ew⟩ := ev' left
    have same := A.orbit_at_regular_value active h ur ew
    exact Set.disjoint_left.mp sep (du hu) (same ▸ ev hw)
  · obtain ⟨w,hw,ew⟩ := dv right
    have same := A.orbit_at_regular_value active h vr ew
    exact Set.disjoint_left.mp sep (du hw) (same.symm ▸ ev hv)

theorem full_coordinate : IsClosedEmbedding (A.flow.height H h.2.2.2) := by
  let := SpherePotential.compact_sphere
  let := (Quotient.mk'_surjective (s:=A.flow.relation)).compactSpace continuous_quotient_mk'
  apply Continuous.isClosedEmbedding (continuous_quot_lift _ h.1)
  intro x y eq
  obtain ⟨a,rfl⟩ := Quotient.mk'_surjective (s:=A.flow.relation) x
  obtain ⟨b,rfl⟩ := Quotient.mk'_surjective (s:=A.flow.relation) y
  exact A.flow.same_orbit.mpr ((A.orbit_iff_height active h a b).mpr eq)

/-- Exactly two points are fixed. They are the unique extrema of the area
potential, and the other orbits fill precisely the intervening open interval. -/
theorem poles_and_range : ∃ a b : Sphere, H a<H b ∧ A.flow.movingᶜ={a,b} ∧
    range H=Icc (H a) (H b) ∧ H '' A.flow.moving=Ioo (H a) (H b) := by
  let := SpherePotential.compact_sphere
  have nonempty : (univ : Set Sphere).Nonempty := ⟨north 0,trivial⟩
  obtain ⟨a,_,lo⟩ := isCompact_univ.exists_isMinOn nonempty h.1.continuousOn
  obtain ⟨b,_,hi⟩ := isCompact_univ.exists_isMaxOn nonempty h.1.continuousOn
  have bounds (p : Sphere) : H a≤H p ∧ H p≤H b := ⟨lo (mem_univ p),hi (mem_univ p)⟩
  have o := (A.global_coordinate active h).2.1
  have regStrict {p : Sphere} (hp : p ∈ A.flow.moving) : H a < H p ∧ H p < H b := by
    obtain ⟨l,u,⟨lp,pu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (o.mem_nhds (show H p∈H '' A.flow.moving from ⟨p,hp,rfl⟩))
    obtain ⟨s,ls,sp⟩ := exists_between lp
    obtain ⟨t,pt,tu⟩ := exists_between pu
    obtain ⟨w,_,rw⟩ := sub ⟨ls,sp.trans pu⟩
    obtain ⟨z,_,rz⟩ := sub ⟨lp.trans pt,tu⟩
    exact ⟨(bounds w).1.trans_lt (rw ▸ sp),pt.trans_le (rz ▸ (bounds z).2)⟩
  have dens := A.regular_dense active
  have interior {s : ℝ} (hs : s∈Ioo (H a) (H b)) : s∈H '' A.flow.moving := by
    obtain ⟨u,hu,ru⟩ := dens.inter_open_nonempty _ (isOpen_lt h.1 (continuous_const (y:=s))) ⟨a,hs.1⟩
    obtain ⟨v,hv,rv⟩ := dens.inter_open_nonempty _ (isOpen_lt (continuous_const (y:=s)) h.1) ⟨b,hs.2⟩
    exact (A.global_coordinate active h).2.2.out (show H u∈H '' A.flow.moving from ⟨u,ru,rfl⟩)
      (show H v∈H '' A.flow.moving from ⟨v,rv,rfl⟩) ⟨hu.le,hv.le⟩
  have ax : a∉A.flow.moving := fun ha => (regStrict ha).1.false
  have bx : b∉A.flow.moving := fun hb => (regStrict hb).2.false
  obtain ⟨t,x,rx⟩ := active
  have ab := regStrict (p:=x) ⟨t,rx⟩
  refine ⟨a,b,ab.1.trans ab.2,?_,?_,?_⟩
  · ext p
    constructor
    · intro hp
      have unique {q : Sphere} (eq : H p=H q) : p=q := by
        obtain ⟨s,es⟩ := (A.orbit_iff_height ⟨t,x,rx⟩ h _ _).mpr eq
        have fp : A.act s p=p := by_contra (fun ne => hp ⟨s,ne⟩)
        exact fp.symm.trans es
      rcases (bounds p).1.eq_or_lt with e|l
      · exact Or.inl (unique e.symm)
      rcases (bounds p).2.eq_or_lt with e|u
      · exact Or.inr (unique e)
      obtain ⟨q,hq,eq⟩ := interior ⟨l,u⟩
      exact False.elim (hp ((unique eq.symm).symm ▸ hq))
    · rintro (rfl|e)
      · exact ax
      · change p=b at e; exact e.symm ▸ bx
  · let := sphere_preconnected
    exact Subset.antisymm (by rintro _ ⟨p,rfl⟩; exact bounds p)
      ((isPreconnected_range h.1).Icc_subset (mem_range_self a) (mem_range_self b))
  · exact Subset.antisymm (by rintro _ ⟨p,hp,rfl⟩; exact regStrict hp) (fun _ hs => interior hs)

/-- Any continuous invariant observable on the horizon descends continuously
and uniquely to its full closed height range. -/
theorem descend {Y : Type*} [TopologicalSpace Y] (v : Sphere → Y) (cv : Continuous v)
    (inv : ∀ t x, v (A.act t x)=v x) :
    ∃! w : range H → Y, Continuous w ∧ ∀ x, w (rangeFactorization H x)=v x := by
  let := SpherePotential.compact_sphere
  let f := rangeFactorization H
  have sur : Surjective f := rangeFactorization_surjective
  let w (s : range H) := v (sur s).choose
  have rep (x : Sphere) : w (f x)=v x := by
    have e := congrArg Subtype.val ((sur (f x)).choose_spec)
    obtain ⟨t,et⟩ := (A.orbit_iff_height active h _ _).mpr e
    exact (inv t _).symm.trans (congrArg v et)
  have quot : IsQuotientMap f := h.1.rangeFactorization.isClosedMap.isQuotientMap h.1.rangeFactorization sur
  refine ⟨w,⟨quot.continuous_iff.mpr (by rwa [show w ∘ f=v from funext rep]),rep⟩,?_⟩
  intro w' hw
  exact funext (fun s => by obtain ⟨x,rfl⟩ := sur s; exact (hw.2 x).trans (rep x).symm)

end KerrNewmanAdSMOTS.SphereOrbits.SmoothCircle
