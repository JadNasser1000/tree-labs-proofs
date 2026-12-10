module
public import KerrNewmanAdSMOTS.SphereHorizon
/-! Stereographic charts on the actual standard sphere, their change of
coordinates and equivariance. They realize the overlap in SphereAtlas. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.RotationAtlas
open Set Real AxialSphere Filter
open PoleTensors (Plane)
open scoped ContDiff Topology

def q (p : Plane) := p.1^2+p.2^2
theorem q_nonneg (p : Plane) : 0≤q p := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem q_pos {p : Plane} (hp : p≠0) : 0<q p := by
  by_contra! h; change p.1^2+p.2^2≤0 at h
  exact hp (Prod.ext (by change p.1=0; nlinarith [sq_nonneg p.1,sq_nonneg p.2])
    (by change p.2=0; nlinarith [sq_nonneg p.1,sq_nonneg p.2]))

def embed (a : ℝ) (ha : a^2=1) (p : Plane) : Sphere :=
  ⟨(a*((1-q p)/(1+q p)),Complex.mk (2*p.1/(1+q p)) (2*p.2/(1+q p))),by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [mul_pow,ha,one_mul]
    field_simp [show 1+q p≠0 by linarith [q_nonneg p]]; unfold q; ring⟩

def domain (a : ℝ) : Set Sphere := {p | 0<1+a*p.val.1}
def coords (a : ℝ) (p : Sphere) : Plane := (p.val.2.re/(1+a*p.val.1),p.val.2.im/(1+a*p.val.1))

theorem covers (p : Sphere) : p ∈ domain 1 ∨ p ∈ domain (-1) := by
  by_cases h : 0≤p.val.1
  · left; change 0<1+1*p.val.1; linarith
  · right; change 0<1+-1*p.val.1; linarith

theorem denom (a : ℝ) (ha : a^2=1) (p : Plane) :
    1+a*(embed a ha p).val.1=2/(1+q p) := by
  change 1+a*(a*((1-q p)/(1+q p)))=_
  field_simp [show 1+q p≠0 by linarith [q_nonneg p]]; linear_combination (1-q p)*ha

theorem left_inv (a : ℝ) (ha : a^2=1) (p : Plane) : coords a (embed a ha p)=p := by
  unfold coords; rw [denom]
  ext <;> dsimp [embed] <;> field_simp [show 1+q p≠0 by linarith [q_nonneg p]]

theorem right_inv (a : ℝ) (ha : a^2=1) (p : Sphere) (hp : p ∈ domain a) : embed a ha (coords a p)=p := by
  have unit := p.property
  rw [Complex.sq_norm,Complex.normSq_apply] at unit
  change 0<1+a*p.val.1 at hp
  have rad : q (coords a p)=(1-a*p.val.1)/(1+a*p.val.1) := by
    simp only [q,coords]; field_simp [hp.ne']; nlinarith only [unit,congrArg (fun t : ℝ => t*p.val.1^2) ha]
  have add : 1+q (coords a p)=2/(1+a*p.val.1) := by rw [rad]; field_simp; ring
  apply Subtype.ext; apply Prod.ext
  · change a*((1-q (coords a p))/(1+q (coords a p)))=p.val.1
    rw [add,rad]; field_simp; nlinarith only [congrArg (fun t : ℝ => t*p.val.1) ha]
  · apply Complex.ext <;> change 2*_/(1+q (coords a p))=_
    all_goals rw [add]; dsimp [coords]; field_simp

theorem overlap (a : ℝ) (ha : a^2=1) {p : Plane} (hp : p≠0) :
    coords (-a) (embed a ha p)=SphereAtlas.inversion p := by
  have nh : 1+q p ≠ 0 := by linarith [q_nonneg p]
  have den : 1+-a*(embed a ha p).val.1=2*q p/(1+q p) := by
    change 1+-a*(a*((1-q p)/(1+q p)))=_
    field_simp; linear_combination (q p-1)*ha
  unfold coords; rw [den]
  change (2*p.1/(1+q p)/(2*q p/(1+q p)),2*p.2/(1+q p)/(2*q p/(1+q p)))=(p.1/q p,p.2/q p)
  ext <;> dsimp only <;> field_simp [(q_pos hp).ne']

theorem overlap_derivative (a : ℝ) (ha : a^2=1) {p : Plane} (hp : p≠0) :
    fderiv ℝ (coords (-a) ∘ embed a ha) p=fderiv ℝ SphereAtlas.inversion p := by
  have eq : (coords (-a) ∘ embed a ha) =ᶠ[nhds p] SphereAtlas.inversion :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hp) (fun _ hx => overlap a ha hx)
  exact eq.fderiv_eq

theorem smooth_transition : ContDiffOn ℝ ∞ SphereAtlas.inversion {p : Plane | p≠0} := by
  have h : ContDiffOn ℝ ∞ q {p : Plane | p≠0} := ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn
  exact (contDiffOn_fst.div h (fun _ hp => (q_pos hp).ne')).prodMk
    (contDiffOn_snd.div h (fun _ hp => (q_pos hp).ne'))

theorem chart (a : ℝ) (ha : a^2=1) : ∃ e : domain a ≃ₜ Plane,
    (∀ x : domain a, e x=coords a x.val) ∧ ∀ p, (e.symm p).val=embed a ha p := by
  have into (p : Plane) : embed a ha p ∈ domain a := by
    change 0<1+a*(embed a ha p).val.1; rw [denom]; exact div_pos (by norm_num) (by linarith [q_nonneg p])
  have dc : Continuous (fun p : domain a => coords a p.val) := by
    have z : Continuous (fun p : domain a => p.val.val.1) := continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)
    have w : Continuous (fun p : domain a => p.val.val.2) := continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)
    have h : Continuous (fun p : domain a => 1+a*p.val.val.1) := continuous_const.add (continuous_const.mul z)
    exact ((Complex.continuous_re.comp w).div h (fun p => p.property.ne')).prodMk
      ((Complex.continuous_im.comp w).div h (fun p => p.property.ne'))
  have de : Continuous (embed a ha) := by
    apply Continuous.subtype_mk
    have h : Continuous q := (continuous_fst.pow 2).add (continuous_snd.pow 2)
    have nh (p : Plane) : 1+q p≠0 := by linarith [q_nonneg p]
    apply Continuous.prodMk
    · exact continuous_const.mul ((continuous_const.sub h).div (continuous_const.add h) nh)
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (((continuous_const.mul continuous_fst).div (continuous_const.add h) nh).prodMk
        ((continuous_const.mul continuous_snd).div (continuous_const.add h) nh))
  let e : domain a ≃ₜ Plane := {
    toFun := fun p => coords a p.val, invFun := fun p => ⟨embed a ha p,into p⟩
    left_inv := fun p => Subtype.ext (right_inv a ha p.val p.property), right_inv := left_inv a ha
    continuous_toFun := dc, continuous_invFun := de.subtype_mk into }
  exact ⟨e,fun _ => rfl,fun _ => rfl⟩

theorem equivariant (a : ℝ) (ha : a^2=1) (u : Circle) (p : Plane) :
    embed a ha (PoleTensors.rotate (u:ℂ).re (u:ℂ).im p)=rotate u (embed a ha p) := by
  have unit := Complex.sq_norm (u:ℂ)
  rw [Circle.norm_coe,one_pow,Complex.normSq_apply] at unit
  have norm : q (PoleTensors.rotate (u:ℂ).re (u:ℂ).im p)=q p := by
    unfold q PoleTensors.rotate; dsimp
    linear_combination -(p.1^2+p.2^2)*unit
  apply Subtype.ext; apply Prod.ext
  · change a*((1-_)/(1+_))=a*((1-_)/(1+_)); rw [norm]
  · apply Complex.ext <;> simp only [embed,AxialSphere.rotate,Complex.mul_re,Complex.mul_im,
      norm] <;> dsimp [PoleTensors.rotate] <;> ring

/-- Smooth functions in the two Cartesian charts provide the scalar input
used by the surface theorem. -/
def scalar (f : Sphere → ℝ) (inv : ∀ u p, f (rotate u p)=f p)
    (reg : ∀ a ha, ContDiff ℝ ∞ (f ∘ embed a ha)) : SphereHorizon.Scalar where
  fn := f
  invariant := inv
  smooth a ha := by
    have e (r : ℝ) : embed a ha (PoleTensors.ray r)=SphereFields.meridian a ha r := by
      apply Subtype.ext; apply Prod.ext
      · simp [embed,SphereFields.meridian,PoleTensors.ray,q]
      · apply Complex.ext
        · change 2*r/(1+(r^2+0^2))=2*r/(1+r^2); ring
        · change 2*0/(1+(r^2+0^2))=0; ring
    have ray : ContDiff ℝ ∞ PoleTensors.ray := contDiff_id.prodMk contDiff_const
    simpa only [Function.comp_def,e] using (reg a ha).comp ray

end KerrNewmanAdSMOTS.RotationAtlas
