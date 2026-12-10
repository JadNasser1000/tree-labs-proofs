module
public import KerrNewmanAdSMOTS.SphereOrbits
public import KerrNewmanAdSMOTS.ActionRigidity

/-! A rational-time symmetry of a connected smooth sphere action is determined
by its first jet at a fixed point. The cyclic average is taken in an initial
stereographic chart, with all chart identities used only as germs. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Set Filter Topology Function ActionMetric RotationAtlas AxialSphere SpherePotential
open PoleTensors (Plane)
open scoped Topology ContDiff

theorem north_dense : DenseRange north := by
  have dense : Dense ({0}ᶜ : Set Plane) := (countable_singleton (0:Plane)).dense_compl ℝ
  have south_all : ∀ p, south p∈closure (range north) := by
    have sub : ({0}ᶜ : Set Plane) ⊆ south ⁻¹' closure (range north) := by
      intro p hp
      have ne : p≠0 := hp
      have inside : south p∈domain 1 := by
        change 0<1+1*((-1)*((1-q p)/(1+q p)))
        have h := q_pos ne
        field_simp [show 0<1+q p by positivity]; linarith
      exact subset_closure ⟨_,right_inv 1 (by norm_num) _ inside⟩
    have cl : IsClosed (south ⁻¹' closure (range north)) :=
      isClosed_closure.preimage (CircleIsometry.open_chart (-1) (by norm_num)).continuous
    have all := closure_minimal sub cl
    rw [dense.closure_eq] at all
    exact fun p => all (mem_univ p)
  intro x
  rcases covers x with hn|hs
  · exact subset_closure ⟨_,right_inv 1 (by norm_num) x hn⟩
  · rw [← right_inv (-1) (by norm_num) x hs]; exact south_all _

theorem sphere_preconnected : PreconnectedSpace Sphere :=
  ⟨north_dense.closure_eq ▸ (isPreconnected_range (CircleIsometry.open_chart 1 (by norm_num)).continuous).closure⟩

theorem connected_open_of_countable_complement {U : Set Sphere} (hU : IsOpen U) (count : Uᶜ.Countable) :
    IsPreconnected U := by
  have e : IsOpenEmbedding north := CircleIsometry.open_chart 1 (by norm_num)
  have rank : 1<Module.rank ℝ Plane := by simp [Plane]; norm_num
  have cc := count.preimage e.injective
  have conn : IsPreconnected (north ⁻¹' U) := by
    simpa using (cc.isPathConnected_compl_of_one_lt_rank rank).isConnected.isPreconnected
  have img := conn.image north e.continuous.continuousOn
  rw [image_preimage_eq_inter_range] at img
  exact img.subset_closure inter_subset_left (north_dense.open_subset_closure_inter hU)

/-- Spatial smoothness at arbitrary times, expressed only where the image is
in the target chart. This condition holds for a smooth circle action. -/
structure SmoothCircle extends CircleIsometry where
  sliceRegular : ∀ (a : ℝ) (ha : a^2=1) (t : ℝ) (p : Plane),
    act t (embed a ha p)∈domain a →
      ContDiffAt ℝ 1 (fun q => localAction act a ha (t,q)) p

namespace SmoothCircle
variable (A : SmoothCircle)
abbrev P (a : ℝ) (ha : a^2=1) (t : ℝ) (q : Plane) := localAction A.act a ha (t,q)

private theorem inside (a : ℝ) (ha : a^2=1) (p : Plane) : embed a ha p∈domain a := by
  obtain ⟨c,_,h⟩ := chart a ha
  rw [← h]; exact (c.symm p).property

private theorem slice_cont (t : ℝ) : Continuous (A.act t) :=
  A.joint.comp (continuous_const.prodMk continuous_id)

theorem repr_near (a : ℝ) (ha : a^2=1) (t : ℝ) (p : Plane)
    (fix : A.act t (embed a ha p)=embed a ha p) :
    (fun q => embed a ha (A.P a ha t q)) =ᶠ[𝓝 p] fun q => A.act t (embed a ha q) := by
  have cont := (A.slice_cont t).comp (CircleIsometry.open_chart a ha).continuous
  have pt : A.act t (embed a ha p)∈domain a := by rw [fix]; exact inside a ha p
  exact ((cont.tendsto p).eventually ((CircleIsometry.domain_open a).mem_nhds pt)).mono
    (fun _ h => right_inv a ha _ h)

private theorem comp_near (a : ℝ) (ha : a^2=1) (t s : ℝ) (p : Plane)
    (fix : A.act s (embed a ha p)=embed a ha p) :
    A.P a ha t ∘ A.P a ha s =ᶠ[𝓝 p] A.P a ha (t+s) := by
  filter_upwards [A.repr_near a ha s p fix] with q h
  change coords a (A.act t (embed a ha (A.P a ha s q)))=coords a (A.act (t+s) (embed a ha q))
  rw [h,A.add]

private theorem mul_fix {t : ℝ} {x : Sphere} (h : A.act t x=x) (i : ℕ) : A.act (i*t) x=x := by
  induction i with
  | zero => simp [A.identity]
  | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,A.add,h,ih]

theorem integer_time (j : ℤ) (x : Sphere) : A.act j x=x :=
  (show A.act j x=A.act 0 x by simpa using (A.period x).int_mul_eq j).trans (A.identity x)

theorem powers_jet (a : ℝ) (ha : a^2=1) (t : ℝ) (p : Plane)
    (fix : A.act t (embed a ha p)=embed a ha p) (i : ℕ) :
    HasFDerivAt (A.P a ha (i*t)) (fderiv ℝ (A.P a ha t) p ^ i) p := by
  let L := fderiv ℝ (A.P a ha t) p
  have differentiable := (A.sliceRegular a ha t p (by rw [fix]; exact inside a ha p)).differentiableAt (by decide)
  induction i with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero,show A.P a ha 0=id from funext (A.initial a ha)]
    exact hasFDerivAt_id p
  | succ i ih =>
    have h := A.mul_fix fix i
    have fp : A.P a ha (i*t) p=p := by change coords a (A.act _ _)=_; rw [h,left_inv]
    have chain := (show HasFDerivAt (A.P a ha t) L (A.P a ha (i*t) p) by rw [fp]; exact differentiable.hasFDerivAt).comp p ih
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ t,pow_succ']
    exact chain.congr_of_eventuallyEq (A.comp_near a ha t _ p h).symm

private def avg (a : ℝ) (ha : a^2=1) (t : ℝ) (m : ℕ) (q : Plane) :=
  (m:ℝ)⁻¹ • ∑ i ∈ Finset.range m, A.P a ha (i*t) q

private theorem identity_germ (a : ℝ) (ha : a^2=1) (t : ℝ) (p : Plane) {m : ℕ} (hm : 0<m)
    {j : ℤ} (period : (m:ℝ)*t=j) (fix : A.act t (embed a ha p)=embed a ha p)
    (jet : fderiv ℝ (A.P a ha t) p=1) :
    A.act t =ᶠ[𝓝 (embed a ha p)] id := by
  let M := A.avg a ha t m
  have each (i : ℕ) : HasFDerivAt (A.P a ha (i*t)) (1 : Plane →L[ℝ] Plane) p := by
    simpa only [jet,one_pow] using A.powers_jet a ha t p fix i
  have dM : HasFDerivAt M (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) p := by
    have h := (HasFDerivAt.fun_sum (u:=Finset.range m) (fun i _ => each i)).const_smul (m:ℝ)⁻¹
    have nz : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    change HasFDerivAt ((m:ℝ)⁻¹ • (fun x => ∑ i ∈ Finset.range m, A.P a ha (i*t) x)) (1 : Plane →L[ℝ] Plane) p
    simpa only [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ nz,one_smul] using h
  have smooth : ContDiffAt ℝ 1 M p :=
    (ContDiffAt.sum (s:=Finset.range m) (fun i _ =>
      A.sliceRegular a ha _ p (by rw [A.mul_fix fix i]; exact inside a ha p))).const_smul (m:ℝ)⁻¹
  let c := smooth.toOpenPartialHomeomorph M dM (by decide)
  have cp : p∈c.source := smooth.mem_toOpenPartialHomeomorph_source dM (by decide)
  have pp : A.P a ha t p=p := by change coords a (A.act t _)=_; rw [fix,left_inv]
  have pc : ContinuousAt (A.P a ha t) p := (A.sliceRegular a ha t p (by rw [fix]; exact inside a ha p)).continuousAt
  rw [← (CircleIsometry.open_chart a ha).map_nhds_eq p]
  apply Filter.eventually_map.mpr
  filter_upwards [A.repr_near a ha t p fix,c.open_source.mem_nhds cp,
    pc.tendsto.eventually (c.open_source.mem_nhds (pp.symm ▸ cp))] with q rep hq hP
  have eq : M (A.P a ha t q)=M q := by
    apply congrArg ((m:ℝ)⁻¹ • ·)
    have step (i : ℕ) : A.P a ha (i*t) (A.P a ha t q)=A.P a ha ((i+1:ℕ)*t) q := by
      change coords a (A.act _ (embed a ha (A.P a ha t q)))=_
      rw [rep,← A.add]; simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]; rfl
    simp_rw [step]
    have sum := Finset.sum_range_sub' (fun i : ℕ => A.P a ha (i*t) q) m
    have last : A.P a ha (m*t) q=q := by
      change coords a (A.act _ _)=_; rw [period,A.integer_time,left_inv]
    symm
    simpa only [Finset.sum_sub_distrib,last,Nat.cast_zero,zero_mul,A.initial,sub_self,sub_eq_zero] using sum
  have eqp : A.P a ha t q=q := c.injOn hP hq eq
  exact rep.symm.trans (congrArg (embed a ha) eqp)

theorem finite_jet_rigidity (a : ℝ) (ha : a^2=1) (t : ℝ) (p : Plane) {m : ℕ} (hm : 0<m)
    {j : ℤ} (period : (m:ℝ)*t=j) (fix : A.act t (embed a ha p)=embed a ha p)
    (jet : fderiv ℝ (fun q => localAction A.act a ha (t,q)) p=1) :
    A.act t=id := by
  let U := {x | A.act t =ᶠ[𝓝 x] id}
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr (fun _ hx => Filter.EventuallyEq.eventuallyEq_nhds hx)
  have closed : IsClosed U := by
    apply isClosed_of_closure_subset
    intro x hx
    have fx : A.act t x=x := closure_minimal (s:=U) (t:={y | A.act t y=y}) (fun _ h => (show A.act t =ᶠ[𝓝 _] id from h).self_of_nhds)
      (isClosed_eq (A.slice_cont t) continuous_id) hx
    have atChart (b : ℝ) (hb : b^2=1) (q : Plane) (rep : embed b hb q=x) : x∈U := by
      have fq : A.act t (embed b hb q)=embed b hb q := rep ▸ fx
      have near := (CircleIsometry.open_chart b hb).isOpenMap.preimage_closure_subset_closure_preimage
        (show q∈embed b hb ⁻¹' closure U by simpa only [mem_preimage,rep] using hx)
      have fr := mem_closure_iff_frequently.mp near
      have same : ∃ᶠ y in 𝓝 q, fderiv ℝ (A.P b hb t) y=1 := fr.mono (fun y hy => by
        have g := (show A.act t =ᶠ[𝓝 (embed b hb y)] id from hy).comp_tendsto
          ((CircleIsometry.open_chart b hb).continuous.tendsto y)
        have e : A.P b hb t =ᶠ[𝓝 y] id := g.mono (fun z hz => by
          change coords b (A.act t (embed b hb z))=z; rw [show A.act t (embed b hb z)=embed b hb z from hz,left_inv])
        exact e.fderiv_eq.trans fderiv_id)
      have dj : fderiv ℝ (A.P b hb t) q=1 := by
        by_contra ne
        exact same ((A.sliceRegular b hb t q (by rw [fq]; exact inside b hb q)).continuousAt_fderiv (by decide) |>.eventually_ne ne)
      rw [← rep]; exact A.identity_germ b hb t q hm period fq dj
    rcases covers x with n|s
    · exact atChart 1 (by norm_num) _ (right_inv 1 (by norm_num) x n)
    · exact atChart (-1) (by norm_num) _ (right_inv (-1) (by norm_num) x s)
  let := sphere_preconnected
  have all : U=univ := (show IsClopen U from ⟨closed,op⟩).eq_univ
    ⟨_,A.identity_germ a ha t p hm period fix jet⟩
  exact funext (fun x => (show x∈U by rw [all]; trivial).self_of_nhds)

private theorem active_rational (active : ∃ t x, A.act t x≠x) :
    ∃ r : ℚ, A.act r ≠ id := by
  by_contra! all
  obtain ⟨t,x,ne⟩ := active
  have eq : (fun s : ℝ => A.act s x)=fun _ => x := Rat.denseRange_cast.equalizer
    (A.joint.comp (continuous_id.prodMk continuous_const)) continuous_const
    (funext (fun r => congrFun (all r) x))
  exact ne (congrFun eq t)

theorem oriented_pow (L : Plane →L[ℝ] Plane) (i : ℕ) :
    orientation (L^i)=(orientation L)^i := by
  induction i with
  | zero => simp [orientation,AreaAction.wedge_eval,PoleTensors.ex,PoleTensors.ey]
  | succ i ih =>
    rw [pow_succ',pow_succ',orientation,mul_apply_eq_comp,
      mul_apply_eq_comp,signed_wedge,← ih]; rfl

private theorem fixed_isolated_in_chart (a : ℝ) (ha : a^2=1) (p : Plane) (r : ℚ)
    (active : A.act r≠id) (fixed : ∀ t, A.act t (embed a ha p)=embed a ha p) :
    ∃ U : Set Plane, IsOpen U ∧ p∈U ∧ ∀ q∈U, A.act r (embed a ha q)=embed a ha q → q=p := by
  let L := fderiv ℝ (A.P a ha r) p
  let B := fderiv ℝ (A.P a ha (r/2)) p
  have smooth (t : ℝ) := A.sliceRegular a ha t p (by rw [fixed]; exact inside a ha p)
  have center (t : ℝ) : A.P a ha t p=p := by change coords a (A.act t _)=_; rw [fixed,left_inv]
  have period : (r.den:ℝ)*(r:ℝ)=r.num := by rw [Rat.cast_def]; field_simp
  have lm : L^r.den=1 := by
    have j := A.powers_jet a ha r p (fixed r) r.den
    have eq : A.P a ha (r.den*r)=id := by
      funext q; change coords a (A.act _ _)=_; rw [period,A.integer_time,left_inv]; rfl
    rw [eq] at j; exact j.unique (hasFDerivAt_id p)
  have lb : L=B^2 := by
    have d := A.powers_jet a ha (r/2) p (fixed _) 2
    norm_num only [Nat.cast_ofNat,show (2:ℝ)*(r/2)=r by ring] at d
    exact d.fderiv
  have op : 0≤orientation L := by rw [lb,oriented_pow]; exact sq_nonneg _
  have o1 : orientation L=1 := (pow_eq_one_iff_of_nonneg op r.den_pos.ne').mp (by
    rw [← oriented_pow,lm]; simp [orientation,AreaAction.wedge_eval,PoleTensors.ex,PoleTensors.ey])
  have area (u v : Plane) : AreaAction.wedge (L u) (L v)=AreaAction.wedge u v := by
    rw [signed_wedge,o1,one_mul]
  let D := L-(1 : Plane →L[ℝ] Plane)
  have inject : Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro k zero
    by_contra ne
    have tangent : L k=k := sub_eq_zero.mp zero
    exact active (A.finite_jet_rigidity a ha r p r.den_pos period (fixed _) <|
      ActionRigidity.linear_identity L r.den_pos lm ne tangent area)
  let E := (D.toLinearMap.linearEquivOfInjective inject rfl).toContinuousLinearEquiv
  let f (q : Plane) := A.P a ha r q-q
  have df : HasFDerivAt f (E : Plane →L[ℝ] Plane) p :=
    ((smooth r).differentiableAt (by decide)).hasFDerivAt.sub (hasFDerivAt_id p)
  have sm : ContDiffAt ℝ 1 f p := (smooth r).sub contDiffAt_id
  let c := sm.toOpenPartialHomeomorph f df (by decide)
  have cp : p∈c.source := sm.mem_toOpenPartialHomeomorph_source df (by decide)
  refine ⟨c.source,c.open_source,cp,?_⟩
  intro q hq fix
  apply c.injOn hq cp
  change A.P a ha r q-q=A.P a ha r p-p
  rw [center,sub_self,sub_eq_zero]
  change coords a (A.act r (embed a ha q))=q
  rw [fix,left_inv]

theorem discrete_axes (active : ∃ t x, A.act t x≠x) : IsDiscrete A.flow.movingᶜ := by
  obtain ⟨r,hr⟩ := A.active_rational active
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have fixed (y : Sphere) (hy : y∈A.flow.movingᶜ) (t : ℝ) : A.act t y=y :=
    by_contra (fun h => hy ⟨t,h⟩)
  have inChart (a : ℝ) (ha : a^2=1) (p : Plane) (rep : embed a ha p=x) :
      ∃ U, IsOpen U ∧ U∩A.flow.movingᶜ={x} := by
    obtain ⟨D,op,pt,unique⟩ := A.fixed_isolated_in_chart a ha p r hr
      (fun t => by rw [rep]; exact fixed _ hx t)
    refine ⟨embed a ha '' D,(CircleIsometry.open_chart a ha).isOpenMap _ op,?_⟩
    ext y
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hy⟩
      rw [unique _ hq (fixed _ hy r),rep]; rfl
    · rintro rfl; exact ⟨⟨p,pt,rep⟩,hx⟩
  rcases covers x with n|s
  · exact inChart 1 (by norm_num) _ (right_inv 1 (by norm_num) x n)
  · exact inChart (-1) (by norm_num) _ (right_inv (-1) (by norm_num) x s)

theorem finite_axes (active : ∃ t x, A.act t x≠x) : A.flow.movingᶜ.Finite := by
  let := SpherePotential.compact_sphere
  exact A.flow.moving_open.isClosed_compl.isCompact.finite (A.discrete_axes active)

theorem regular_connected (active : ∃ t x, A.act t x≠x) : IsPreconnected A.flow.moving :=
  connected_open_of_countable_complement A.flow.moving_open (A.finite_axes active).countable

/-- The regular orbits of the original sphere are parametrized globally
by the intrinsic area potential on one open interval of real heights. -/
theorem global_coordinate (active : ∃ t x, A.act t x≠x) {H : Sphere → ℝ} (h : A.Potential H) :
    IsOpenEmbedding (A.flow.regularFlow.height (H ∘ Subtype.val) (fun t x => h.2.2.2 t x)) ∧
      IsOpen (H '' A.flow.moving) ∧ OrdConnected (H '' A.flow.moving) := by
  let F := A.flow.regularFlow
  let G := F.height (H ∘ Subtype.val) (fun t x => h.2.2.2 t x)
  let : PreconnectedSpace A.flow.moving := isPreconnected_iff_preconnectedSpace.mp (A.regular_connected active)
  let : PreconnectedSpace F.Orbits := ⟨by
    have hs : Surjective F.project := Quotient.mk'_surjective (s:=F.relation)
    rw [← hs.range_eq]; exact isPreconnected_range (show Continuous F.project from continuous_quotient_mk')⟩
  let := F.hausdorff
  have eq : range G=H '' A.flow.moving := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := Quotient.mk'_surjective (s:=F.relation) z
      exact ⟨_,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨F.project ⟨x,hx⟩,rfl⟩
  have main := OrbitInterval.global_coordinate (X:=F.Orbits) (f:=G) (A.local_coordinate h)
  exact ⟨main.1,eq ▸ main.2.1,eq ▸ main.2.2⟩

end SmoothCircle
end KerrNewmanAdSMOTS.SphereOrbits
