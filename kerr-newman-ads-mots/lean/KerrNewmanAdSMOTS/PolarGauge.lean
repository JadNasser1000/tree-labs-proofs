module
public import KerrNewmanAdSMOTS.PolarMetric
/-! Change of angular coordinate for a general invariant positive metric.
The raw metric may have a meridional-angular cross term. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.PolarGauge
open Set Real MeasureTheory
open scoped ContDiff
abbrev heights := Icc (-1:ℝ) 1

private theorem positive_extension (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hp : ∀ x ∈ heights, 0 < f x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ (∃ ε, 0 < ε ∧ ∀ t, ε ≤ g t) ∧ EqOn g f heights := by
  obtain ⟨t,ht,tm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) hf.continuous.continuousOn
  let c := f t/2
  have hc : 0 < c := half_pos (hp t ht)
  let χ (x : ℝ) := smoothTransition ((f x-c)/c)
  let g (x : ℝ) := c + χ x*(f x-c)
  have sm : ContDiff ℝ 2 χ := smoothTransition.contDiff.comp ((hf.sub contDiff_const).div_const c)
  refine ⟨g,contDiff_const.add (sm.mul (hf.sub contDiff_const)),⟨c,hc,fun x => ?_⟩,fun x hx => ?_⟩
  · by_cases h : c ≤ f x
    · exact le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr h))
    · have hz : χ x=0 := smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_of_not_ge h)) hc.le)
      simp [g,hz]
  · have hmin : f t ≤ f x := tm hx
    have h1 : 1 ≤ (f x-c)/c := (le_div_iff₀ hc).2 (by dsimp [c]; linarith)
    simp [g,χ,smoothTransition.one_of_one_le h1]

/-- Raw latitude coefficients. The angular period is 2π and z=-cos θ.
The angular, mixed and radial coefficients in (z,φ) are respectively
(1-z²)H, (1-z²)C and E/(1-z²). Pole isotropy gives E=H at both ends. -/
structure Raw where
  E : ℝ → ℝ
  H : ℝ → ℝ
  C : ℝ → ℝ
  smoothE : ContDiff ℝ 2 E
  smoothH : ContDiff ℝ 2 H
  smoothC : ContDiff ℝ 2 C
  posH : ∀ t ∈ heights, 0 < H t
  posDet : ∀ t ∈ heights, 0 < E t*H t-(1-t^2)^2*(C t)^2
  isotropySouth : E (-1)=H (-1)
  isotropyNorth : E 1=H 1

/-- Derives meridional speed, orbit norm and the angular shear from the
positive metric. Both pole identities in PolarMetric follow from isotropy. -/
theorem normalize (D : Raw) : ∃ (P : PolarMetric) (twist : ℝ → ℝ),
    ContDiff ℝ 2 twist ∧ ∀ z ∈ heights, P.h z^2 = D.H z ∧
      twist z*D.H z = D.C z ∧ P.v z^2*D.H z = D.E z*D.H z-(1-z^2)^2*(D.C z)^2 := by
  obtain ⟨H,hH,⟨a,ha,hA⟩,eH⟩ := positive_extension D.H D.smoothH D.posH
  let det (z : ℝ) := D.E z*D.H z-(1-z^2)^2*(D.C z)^2
  have ddet : ContDiff ℝ 2 det := (D.smoothE.mul D.smoothH).sub
    (((contDiff_const.sub (contDiff_id.pow 2)).pow 2).mul (D.smoothC.pow 2))
  let horizontal (z : ℝ) := det z/H z
  have hp (z : ℝ) : 0 < H z := ha.trans_le (hA z)
  have dhoriz : ContDiff ℝ 2 horizontal := ddet.div hH (fun z => (hp z).ne')
  obtain ⟨V,hV,⟨c,hc,hC⟩,eV⟩ := positive_extension horizontal dhoriz
    (fun z hz => div_pos (D.posDet z hz) (hp z))
  have vp (z : ℝ) : 0 < V z := hc.trans_le (hC z)
  have pole {z : ℝ} (hz : z ∈ heights) (sq : z^2=1) (eq : D.E z=D.H z) : sqrt (H z)=sqrt (V z) := by
    rw [eV hz]; change sqrt (H z) = sqrt (det z/H z)
    rw [eH hz]; congr 1; unfold det
    rw [sq,eq]; field_simp [(D.posH z hz).ne']; ring
  let P : PolarMetric := {
    h := fun z => sqrt (H z), v := fun z => sqrt (V z)
    h_smooth := hH.sqrt (fun z => (hp z).ne'), v_smooth := hV.sqrt (fun z => (vp z).ne')
    h_lower := ⟨sqrt a,sqrt_pos.mpr ha,fun z => sqrt_le_sqrt (hA z)⟩
    v_lower := ⟨sqrt c,sqrt_pos.mpr hc,fun z => sqrt_le_sqrt (hC z)⟩
    south := pole (by constructor <;> norm_num) (by norm_num) D.isotropySouth
    north := pole (by constructor <;> norm_num) (by norm_num) D.isotropyNorth }
  refine ⟨P,fun z => D.C z/H z,D.smoothC.div hH (fun z => (hp z).ne'),fun z hz => ?_⟩
  change (sqrt (H z))^2 = _ ∧ _ ∧ (sqrt (V z))^2*_ = _
  rw [sq_sqrt (hp z).le,sq_sqrt (vp z).le,eV hz]
  simp [horizontal,det,eH hz,(D.posH z hz).ne']

def angleShift (twist : ℝ → ℝ) (z : ℝ) := ∫ t in (0:ℝ)..z, twist t

theorem orthogonal_chart (D : Raw) : ∃ (P : PolarMetric) (shift : ℝ → ℝ),
    ContDiff ℝ 2 shift ∧ ∀ t ∈ Ioo (-1:ℝ) 1, ∀ u w : ℝ,
      D.E t/(1-t^2)*u^2 + 2*(1-t^2)*D.C t*u*w + (1-t^2)*D.H t*w^2 =
      (P.v t)^2/(1-t^2)*u^2 + (1-t^2)*(P.h t)^2*(w+deriv shift t*u)^2 := by
  obtain ⟨P,b,hb,e⟩ := normalize D
  have d (t : ℝ) : HasDerivAt (angleShift b) (b t) t :=
    (hb.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have sm : ContDiff ℝ 2 (angleShift b) := by
    rw [show (2:ℕ∞ω)=1+1 from rfl,contDiff_succ_iff_deriv]
    exact ⟨fun x => (d x).differentiableAt,by simp,(funext fun x => (d x).deriv).symm ▸ hb.of_le (by decide : (1:ℕ∞ω) ≤ 2)⟩
  refine ⟨P,angleShift b,sm,fun t ht u w => ?_⟩
  obtain ⟨eh,ec,ev⟩ := e t (Ioo_subset_Icc_self ht)
  have pos : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith [ht.1])]
  rw [(d t).deriv,eh,← ec]
  rw [← ec] at ev
  have hh := D.posH t (Ioo_subset_Icc_self ht)
  have eq : (P.v t)^2 = D.E t - (1-t^2)^2*(b t)^2*D.H t := by
    apply mul_right_cancel₀ hh.ne'
    linear_combination ev
  rw [eq]; field_simp; ring

end KerrNewmanAdSMOTS.PolarGauge
