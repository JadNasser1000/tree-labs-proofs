import GreenAbel

namespace ModularTwelve
open Real MeasureTheory Set Filter

/-- Density used to superpose the elementary Abel potentials. -/
noncomputable def layerWeight (z s : ℝ) := z/(s*√(z^2-s^2))

private theorem scaled_sqrt {z s : ℝ} (sp : 0<s) (zs : s<z) :
    √((z/s)^2-1)=√(z^2-s^2)/s := by
  have p : 0<z^2-s^2 := by nlinarith only [mul_pos (sub_pos.mpr zs) (show 0<z+s by linarith)]
  rw [show (z/s)^2-1=(z^2-s^2)/s^2 by field_simp, sqrt_div p.le,sqrt_sq sp.le]

theorem layer_weight_integral {z : ℝ} (zo : 1<z) :
    (∫ s in Ioo 1 z,layerWeight z s)=arcosh z := by
  let f := fun s : ℝ => arcosh (z/s)
  let U := Ioo 1 z
  have zp := one_pos.trans zo
  have inner {s : ℝ} (hs : s∈U) : 1<z/s := (one_lt_div (one_pos.trans hs.1)).mpr hs.2
  have ord {s : ℝ} (hs : s∈U) : z/s<z := div_lt_self zp hs.1
  have im : f '' U=Ioo 0 (arcosh z) := by
    ext t; constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨arcosh_pos (inner hs),(arcosh_lt_arcosh (one_pos.trans (inner hs)) zp).mpr (ord hs)⟩
    · intro ht
      have cp := cosh_pos t
      have cz : cosh t<z := by
        rw [←cosh_arcosh zo.le]; exact cosh_strictMonoOn ht.1.le (arcosh_nonneg zo.le) ht.2
      have sc : z/cosh t∈U := ⟨(one_lt_div cp).mpr cz,div_lt_self zp (one_lt_cosh.mpr ht.1.ne')⟩
      refine ⟨z/cosh t,sc,?_⟩
      dsimp only [f]; rw [show z/(z/cosh t)=cosh t by field_simp,arcosh_cosh ht.1.le]
  have inj : InjOn f U := by
    intro s hs t ht h
    have H := congrArg cosh h
    change cosh (arcosh (z/s))=cosh (arcosh (z/t)) at H
    rw [cosh_arcosh (inner hs).le,cosh_arcosh (inner ht).le] at H
    have k := (div_eq_div_iff (one_pos.trans hs.1).ne' (one_pos.trans ht.1).ne').mp H
    exact ((mul_right_inj' zp.ne').mp k).symm
  have D (s : ℝ) (hs : s∈U) : HasDerivWithinAt f (-layerWeight z s) U s := by
    have sp := one_pos.trans hs.1
    have v := (hasDerivAt_arcosh (inner hs)).comp s ((hasDerivAt_const s z).div (hasDerivAt_id s) sp.ne')
    apply HasDerivAt.hasDerivWithinAt
    convert v using 1
    · rfl
    · change -layerWeight z s=(√((z/s)^2-1))⁻¹*((0*s-z*1)/s^2)
      rw [scaled_sqrt sp hs.2]
      have p : 0<z^2-s^2 := by nlinarith only [mul_pos (sub_pos.mpr hs.2) (add_pos zp sp)]
      have rp := sqrt_pos.mpr p
      unfold layerWeight; field_simp; ring
  have H := integral_image_eq_integral_abs_deriv_smul (s:=U) measurableSet_Ioo D inj (fun _ : ℝ => (1:ℝ))
  rw [im,setIntegral_const,Measure.real,volume_Ioo,sub_zero,ENNReal.toReal_ofReal (arcosh_nonneg zo.le),smul_eq_mul,mul_one] at H
  apply Eq.trans _ H.symm
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs; have sp := one_pos.trans hs.1
  have nn : 0≤layerWeight z s := div_nonneg zp.le (mul_nonneg sp.le (sqrt_nonneg _))
  simp only [abs_neg,abs_of_nonneg nn,smul_eq_mul,mul_one]

private theorem edge_sinh : sinh (π*spinEdge)=1 := by
  rw [spinEdge,mul_div_assoc']; exact critical_slit_value.2

set_option maxHeartbeats 800000 in
/-- Changing variables to the dimensionless Abel coordinate integrates each
physical layer against the very same hyperbolic logarithm. -/
theorem physical_layer_abel {x s : ℝ} (xe : spinEdge≤x) (hs : 1<s) :
    (∫ y in (Ioi spinEdge ∩ {y : ℝ | s<sinh (π*y)}),
      layerWeight (sinh (π*y)) s * abelLoss (cosh (π*x)) (π*y)) =
      (1/(π*s))*(∫ t in Ioi (0:ℝ),abelLoss (cosh (π*x)/√(1+s^2)) t) := by
  let a := √(1+s^2)
  let X := cosh (π*x)
  let S := Ioi spinEdge ∩ {y : ℝ | s<sinh (π*y)}
  let f := fun y : ℝ => arcosh (cosh (π*y)/a)
  have sp := one_pos.trans hs
  have ap : 0<a := sqrt_pos.mpr (by positivity)
  have aa : a^2=1+s^2 := sq_sqrt (by positivity)
  have ao : 1<a := (sq_lt_sq₀ zero_le_one ap.le).mp (by nlinarith only [aa,sq_pos_of_pos sp])
  have ep : 0<spinEdge := half_pos critical_slit_value.1
  have xp : 0<x := ep.trans_le xe
  have sm : MeasurableSet S := measurableSet_Ioi.inter (measurableSet_lt measurable_const (by fun_prop))
  have base {y : ℝ} (hy : y∈S) : a<cosh (π*y) := by
    have u : s<sinh (π*y) := hy.2
    have v := (sq_lt_sq₀ sp.le (sp.trans u).le).mpr u
    exact (sq_lt_sq₀ ap.le (cosh_pos _).le).mp (by linarith only [v,aa,cosh_sq_sub_sinh_sq (π*y)])
  have co {y : ℝ} (hy : y∈S) : cosh (f y)=cosh (π*y)/a := cosh_arcosh ((one_lt_div ap).mpr (base hy)).le
  have im : f '' S=Ioi 0 := by
    ext t; constructor
    · rintro ⟨y,hy,rfl⟩; exact arcosh_pos ((one_lt_div ap).mpr (base hy))
    · intro ht
      let y := arcosh (a*cosh t)/π
      have tp : 0<t := ht
      have ac : a<a*cosh t := lt_mul_of_one_lt_right ap (one_lt_cosh.mpr tp.ne')
      have ay : 1<a*cosh t := ao.trans ac
      have yp : 0<y := div_pos (arcosh_pos ay) pi_pos
      have C : cosh (π*y)=a*cosh t := by unfold y; rw [mul_div_cancel₀ _ pi_ne_zero,cosh_arcosh ay.le]
      have V := cosh_sq_sub_sinh_sq (π*y)
      have sqc := (sq_lt_sq₀ ap.le (ap.trans ac).le).mpr ac
      rw [←C] at sqc
      have sy : s<sinh (π*y) := (sq_lt_sq₀ sp.le (sinh_pos_iff.mpr (mul_pos pi_pos yp)).le).mp
        (by linarith only [aa,sqc,V])
      have ey : spinEdge<y := by
        have W := sinh_lt_sinh.mp (edge_sinh ▸ hs.trans sy)
        exact (mul_lt_mul_iff_right₀ pi_pos).mp W
      refine ⟨y,⟨ey,sy⟩,?_⟩
      dsimp only [f]; rw [C,mul_div_cancel_left₀ _ ap.ne',arcosh_cosh tp.le]
  have inj : InjOn f S := by
    intro u hu v hv eq
    have H := congrArg cosh eq
    rw [co hu,co hv,div_left_inj₀ ap.ne'] at H
    have V := cosh_strictMonoOn.injOn (mul_nonneg pi_pos.le (ep.trans hu.1).le)
      (mul_nonneg pi_pos.le (ep.trans hv.1).le) H
    exact (mul_right_inj' pi_ne_zero).mp V
  let deriv := fun y => π*sinh (π*y)/√(sinh (π*y)^2-s^2)
  have D (y : ℝ) (hy : y∈S) : HasDerivWithinAt f (deriv y) S y := by
    have dc : HasDerivAt (fun z : ℝ => cosh (π*z)/a) ((sinh (π*y)*π)/a) y := by
      simpa using (((hasDerivAt_id y).const_mul π).cosh).div_const a
    have W := (hasDerivAt_arcosh (x:=cosh (π*y)/a) ((one_lt_div ap).mpr (base hy))).comp y dc
    apply HasDerivAt.hasDerivWithinAt
    convert W using 1
    · rfl
    · change deriv y=(√((cosh (π*y)/a)^2-1))⁻¹*(sinh (π*y)*π/a)
      rw [scaled_sqrt ap (base hy)]
      rw [show cosh (π*y)^2-a^2=sinh (π*y)^2-s^2 by linarith only [cosh_sq_sub_sinh_sq (π*y),aa]]
      dsimp only [deriv]; field_simp
  have H := integral_image_eq_integral_abs_deriv_smul sm D inj (fun t => abelLoss (X/a) t)
  rw [im] at H
  rw [H,←integral_const_mul]
  apply integral_congr_ae
  change ∀ᵐ y : ℝ ∂volume.restrict S, _=_
  rw [ae_restrict_iff' sm]
  have atom : ∀ᵐ y : ℝ ∂volume, y∉({x}:Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [atom] with y ne
  intro hy
  have sy : s<sinh (π*y) := hy.2
  have rp : 0<sinh (π*y)^2-s^2 := sub_pos.mpr ((sq_lt_sq₀ sp.le (sp.trans sy).le).mpr sy)
  have dd : 0<deriv y := div_pos (mul_pos pi_pos (sp.trans sy)) (sqrt_pos.mpr rp)
  have neq : cosh (π*y)-X≠0 := by
    intro hh; apply ne
    have U := cosh_strictMonoOn.injOn (mul_nonneg pi_pos.le (ep.trans hy.1).le) (mul_nonneg pi_pos.le xp.le) (sub_eq_zero.mp hh)
    exact (mul_right_inj' pi_ne_zero).mp U
  have ax : 0<cosh (π*y)+X := add_pos (cosh_pos _) (cosh_pos _)
  have eq : abelLoss (X/a) (f y)=abelLoss X (π*y) := by
    unfold abelLoss; rw [co hy,←add_div,←sub_div,abs_div,abs_of_pos ap,
      log_div ax.ne' ap.ne',log_div (abs_ne_zero.mpr neq) ap.ne']; ring
  rw [eq,abs_of_pos dd,smul_eq_mul]
  dsimp only [deriv,layerWeight]; field_simp; ring

end ModularTwelve
