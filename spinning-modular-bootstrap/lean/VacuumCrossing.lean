import DiskBarrier

namespace ModularTwelve
open Real MeasureTheory Set

noncomputable def quadrantVolume : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ici 0)).prod (volume.restrict (Ici 0))

/-- Negative Fourier cosine transform of the real-plane data, evaluated in complex variables. -/
noncomputable def fourierContinuation (A : ℝ) (f : ℝ × ℝ → ℝ) (z : ℂ × ℂ) : ℂ :=
  -((2*A/π:ℝ):ℂ)*(∫ p, (f p : ℂ)*Complex.cos (((A*p.1:ℝ):ℂ)*z.1)*
    Complex.cos (((A*p.2:ℝ):ℂ)*z.2) ∂quadrantVolume)

noncomputable def vacuumEvaluation (α : ℝ) (f : ℝ × ℝ → ℝ) : ℂ :=
  let F := fourierContinuation (4*π*α) f
  let z := ((√(1-1/α):ℝ):ℂ)*Complex.I
  F (Complex.I,Complex.I)-2*F (z,Complex.I)+F (z,z)

private noncomputable def imagWeight (A u v : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  f p*cosh ((A*p.1)*u)*cosh ((A*p.2)*v)

private theorem imaginary_value (A u v : ℝ) (f : ℝ × ℝ → ℝ) :
    fourierContinuation A f ((u:ℂ)*Complex.I,(v:ℂ)*Complex.I) =
      ((-(2*A/π)*(∫ p,imagWeight A u v f p ∂quadrantVolume) : ℝ):ℂ) := by
  unfold fourierContinuation
  rw [Complex.ofReal_mul,Complex.ofReal_neg,←integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp [imagWeight,←mul_assoc,Complex.cos_mul_I]

private theorem imag_int {A ε u v : ℝ} (hA : 0≤A) (hε : 0≤ε)
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p => |f p| * exp ((A+ε)*(p.1+p.2))) quadrantVolume) :
    Integrable (imagWeight A u v f) quadrantVolume := by
  apply hi.mono' (by apply Measurable.aestronglyMeasurable; unfold imagWeight; fun_prop)
  have aeQ : ∀ᵐ p ∂quadrantVolume, 0≤p.1 ∧ 0≤p.2 := by
    unfold quadrantVolume
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)
  filter_upwards [aeQ] with p hp
  have bound (t a : ℝ) (ht : 0≤t) (ha : a∈Icc (0:ℝ) 1) :
      cosh (A*t*a) ≤ exp ((A+ε)*t) := by
    have H := cosh_add_sinh (A*t*a)
    have hp := sinh_nonneg_iff.2 (mul_nonneg (mul_nonneg hA ht) ha.1)
    apply (show cosh (A*t*a)≤exp (A*t*a) by linarith).trans
    exact Real.exp_le_exp.2 ((mul_le_of_le_one_right (mul_nonneg hA ht) ha.2).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε) ht))
  change ‖f p*cosh (A*p.1*u)*cosh (A*p.2*v)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (cosh_pos _),abs_of_pos (cosh_pos _)]
  rw [mul_assoc,mul_add,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (bound _ _ hp.1 hu) (bound _ _ hp.2 hv)
    (cosh_pos _).le (exp_pos _).le) (abs_nonneg _)

/-- The signed vacuum crossing identity follows from the actual four cosine evaluations,
parity under swapping coordinates, and the strict weighted integrability hypothesis. -/
theorem fourier_vacuum_crossing {α ε : ℝ} (hα : 2≤α) (hε : 0<ε)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hs : ∀ p,f p.swap=f p)
    (hi : Integrable (fun p => |f p| * exp ((4*π*α+ε)*(p.1+p.2))) quadrantVolume) :
    vacuumEvaluation α f =
      ((-(2*(4*π*α)/π)*(∫ p,f p*(vacuumChiral α p.1*vacuumChiral α p.2) ∂quadrantVolume):ℝ):ℂ) := by
  let A := 4*π*α
  let t := √(1-1/α)
  have ha : 0<α := by linarith
  have hA : 0≤A := by dsimp [A]; positivity
  have ht : t∈Icc 0 1 := ⟨sqrt_nonneg _,sqrt_le_one.2 (by linarith [one_div_pos.mpr ha])⟩
  have h1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  let M := fun u v => ∫ p,imagWeight A u v f p ∂quadrantVolume
  have cross : M 1 t=M t 1 := by
    refine Eq.trans ?_ (integral_prod_swap (μ:=(volume : Measure ℝ).restrict (Ici 0))
      (ν:=(volume : Measure ℝ).restrict (Ici 0)) (imagWeight A t 1 f))
    apply integral_congr_ae
    filter_upwards with p
    simp [imagWeight,hs,mul_assoc,mul_comm,mul_left_comm]
  have ii (u v : ℝ) (hu : u∈Icc 0 1) (hv : v∈Icc 0 1) := imag_int hA hε.le hu hv hf hi
  have W : (∫ p,f p*(vacuumChiral α p.1*vacuumChiral α p.2) ∂quadrantVolume) =
      M 1 1-M t 1-M 1 t+M t t := by
    let p11 := imagWeight A 1 1 f
    let pt1 := imagWeight A t 1 f
    let p1t := imagWeight A 1 t f
    let ptt := imagWeight A t t f
    have subI : Integrable (fun p => p11 p - pt1 p) quadrantVolume := (ii 1 1 h1 h1).sub (ii t 1 ht h1)
    have subII : Integrable (fun p => p11 p - pt1 p - p1t p) quadrantVolume := subI.sub (ii 1 t h1 ht)
    calc
      _ = ∫ p, p11 p - pt1 p - p1t p + ptt p ∂quadrantVolume := by
        apply integral_congr_ae
        filter_upwards with p
        dsimp [p11,pt1,p1t,ptt,imagWeight,vacuumChiral,chiral,A,t]
        ring_nf
      _ = _ := by
        rw [integral_add subII (ii t t ht ht), integral_sub subI (ii 1 t h1 ht),
          integral_sub (ii 1 1 h1 h1) (ii t 1 ht h1)]
  have val (u v : ℝ) := imaginary_value A u v f
  have v11 := val 1 1
  have vt1 := val t 1
  have vtt := val t t
  simp only [Complex.ofReal_one,one_mul] at v11 vt1
  dsimp only [vacuumEvaluation]
  change fourierContinuation A f _-2*fourierContinuation A f _+fourierContinuation A f _=_
  rw [v11,vt1,vtt,W,cross]
  dsimp [M,A]
  push_cast
  ring

end ModularTwelve
