module
public import KerrNewmanAdSMOTS.PatchRegularity

/-! Affine rescaling of the physical patch at an arbitrary regular latitude.
The normalized metric and normal connection follow from its differential. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.LatitudePatch
open Real Set Filter Function SphereHorizon SphereAtlas TubeBound TubeDifferential
open PoleTensors (Plane ex ey)
open scoped Topology ContDiff
variable (D : Data)

def radialScale (x : ℝ) := sqrt ((Surface.reduced D).f x)/sqrt D.polar.radiusSq
def angularScale (x : ℝ) := (sqrt D.polar.radiusSq*sqrt ((Surface.reduced D).f x))⁻¹
def affine (x : ℝ) (p : V) : Plane := (coord x (radialScale D x) (p 2),angularScale D x*p 3)
def patch (x : ℝ) := orthogonal D (D.polar.heightOfArea x) ∘ affine D x
def profileAt (f : ℝ → ℝ) (x : ℝ) := profile f x (radialScale D x)

theorem affine_derivative (x : ℝ) (p : V) :
    HasFDerivAt (affine D x)
      (((radialScale D x) • (ContinuousLinearMap.proj (2:Fin 4) : V →L[ℝ] ℝ)).prod
       ((angularScale D x) • (ContinuousLinearMap.proj (3:Fin 4) : V →L[ℝ] ℝ))) p := by
  have d := ((hasFDerivAt_const x p).add ((ContinuousLinearMap.proj (2:Fin 4) : V →L[ℝ] ℝ).hasFDerivAt.const_smul (radialScale D x))).prodMk
    ((ContinuousLinearMap.proj (3:Fin 4) : V →L[ℝ] ℝ).hasFDerivAt.const_smul (angularScale D x))
  rw [zero_add] at d; exact d

theorem patch_smooth {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) : ContDiffAt ℝ ∞ (patch D x) 0 := by
  have sm : ContDiff ℝ ∞ (affine D x) := (contDiff_const.add (contDiff_const.mul (ContinuousLinearMap.proj (2:Fin 4) : V →L[ℝ] ℝ).contDiff)).prodMk
    (contDiff_const.mul (ContinuousLinearMap.proj (3:Fin 4) : V →L[ℝ] ℝ).contDiff)
  apply (smooth_patch D _ (u:=affine D x 0) (by simpa [affine,coord] using hx)).comp 0 sm.contDiffAt

theorem profile_smooth {f : ℝ → ℝ} {x : ℝ} (smooth : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (profileAt D f x) 0 := by
  have c : ContDiff ℝ ∞ (coord x (radialScale D x)) := contDiff_const.add (contDiff_const.mul contDiff_id)
  have zero : coord x (radialScale D x) 0=x := by simp [coord]
  exact (((zero.symm ▸ smooth).comp 0 c.contDiffAt).div_const _)

theorem scales {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    (radialScale D x)^2=(Surface.reduced D).f x/D.polar.radiusSq ∧
    (angularScale D x)^2=(D.polar.radiusSq*(Surface.reduced D).f x)⁻¹ ∧
    angularScale D x*(Surface.reduced D).f x=radialScale D x := by
  have fp := (Surface.reduced D).hf_pos x hx
  have rp := D.polar.radiusSq_pos
  refine ⟨by simp [radialScale,div_pow,sq_sqrt fp.le,sq_sqrt rp.le],
    by simp [angularScale,mul_pow,sq_sqrt rp.le,sq_sqrt fp.le],?_⟩
  unfold angularScale radialScale
  field_simp [(sqrt_pos.mpr rp).ne',(sqrt_pos.mpr fp).ne']; rw [sq_sqrt fp.le]

theorem normalized {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) {p : V} (inside : (affine D x p).1∈Ioo (-1:ℝ) 1) :
    let N := patch D x; let F := (Surface.reduced D).f; let h := profileAt D F x (p 2)
    let G := D.metric.north.q (N p); let W := D.form.north (N p)
    let U := fderiv ℝ N p (axis 2); let V' := fderiv ℝ N p (axis 3)
    G U U=h⁻¹ ∧ G U V'=0 ∧ G V' V'=h ∧
      W U=radialScale D x*(Surface.reduced D).ωx (affine D x p).1 ∧
      W V'=angularScale D x*F (affine D x p).1*(Surface.reduced D).w (affine D x p).1 := by
  let y := affine D x p
  let g := orthogonal D (D.polar.heightOfArea x)
  let j := fderiv ℝ g y
  let M := D.metric.north.q (g y)
  let W := D.form.north (g y)
  let F := (Surface.reduced D).f
  let r := D.polar.radiusSq
  let a := radialScale D x
  let b := angularScale D x
  have df := ((smooth_patch D (D.polar.heightOfArea x) inside).differentiableAt (by simp)).hasFDerivAt.comp p (affine_derivative D x p)
  have u : fderiv ℝ (patch D x) p (axis 2)=a • j ex := by
    change fderiv ℝ (g ∘ affine D x) p _=_
    rw [df.fderiv,ContinuousLinearMap.comp_apply,← map_smul]
    congr 1; apply Prod.ext <;> simp [a,ex,axis,smul_eq_mul]
  have v : fderiv ℝ (patch D x) p (axis 3)=b • j ey := by
    change fderiv ℝ (g ∘ affine D x) p _=_
    rw [df.fderiv,ContinuousLinearMap.comp_apply,← map_smul]
    congr 1; apply Prod.ext <;> simp [b,ey,axis,smul_eq_mul]
  obtain ⟨m1,m2,m3,o1,o2⟩ := area_coefficients D (D.polar.heightOfArea x) inside
  change M (j ex) (j ex)=r/F y.1 at m1
  change M (j ex) (j ey)=0 at m2
  change M (j ey) (j ey)=r*F y.1 at m3
  change W (j ex)=(Surface.reduced D).ωx y.1 at o1
  change W (j ey)=F y.1*(Surface.reduced D).w y.1 at o2
  change M _ _=(F y.1/F x)⁻¹ ∧ M _ _=0 ∧ M _ _=F y.1/F x ∧ W _=_ ∧ W _=_
  rw [u,v]; simp only [map_smul,smul_apply,smul_eq_mul,m1,m2,m3,o1,o2,mul_zero,true_and]
  obtain ⟨aa,bb,_⟩ := scales D hx
  change a^2=F x/r at aa
  change b^2=(r*F x)⁻¹ at bb
  have rn : r≠0 := D.polar.radiusSq_pos.ne'
  have fx : F x≠0 := ((Surface.reduced D).hf_pos _ hx).ne'
  have fy : F y.1≠0 := ((Surface.reduced D).hf_pos _ inside).ne'
  refine ⟨?_,?_,?_⟩
  · rw [← mul_assoc,← sq,aa]; field_simp
  · rw [← mul_assoc,← sq,bb]; field_simp
  · exact ⟨rfl,(mul_assoc _ _ _).symm⟩

end KerrNewmanAdSMOTS.LatitudePatch
