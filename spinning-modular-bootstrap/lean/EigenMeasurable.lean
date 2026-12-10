import RealDifference

namespace ModularTwelve
open Real MeasureTheory Set

private theorem l1_of_imaginary {A u v : ℝ} {f : ℝ × ℝ → ℝ}
    (hv : fourierContinuation A f ((u:ℂ)*Complex.I,(v:ℂ)*Complex.I)≠0) :
    Integrable f quadrantVolume := by
  let wt := fun p : ℝ × ℝ => cosh (A*p.1*u)*cosh (A*p.2*v)
  let K := fun p : ℝ × ℝ => (f p:ℂ)*(wt p:ℂ)
  have eq : fourierContinuation A f ((u:ℂ)*Complex.I,(v:ℂ)*Complex.I)=
      -((2*A/π:ℝ):ℂ)*(∫ p,K p ∂quadrantVolume) := by
    unfold fourierContinuation
    apply congrArg (fun x : ℂ => -((2*A/π:ℝ):ℂ)*x)
    apply integral_congr_ae
    filter_upwards with p
    simp [K,wt,←mul_assoc,Complex.cos_mul_I]
  have ki : Integrable K quadrantVolume := by
    by_contra h
    exact hv (by rw [eq,integral_undef h,mul_zero])
  have wp (p : ℝ × ℝ) : 1≤wt p := by
    simpa only [one_mul] using mul_le_mul (one_le_cosh (A*p.1*u)) (one_le_cosh (A*p.2*v)) zero_le_one (cosh_pos _).le
  have wtC : Continuous (fun p => (wt p:ℂ)) := by dsimp [wt]; fun_prop
  have fm : AEStronglyMeasurable (fun p => (f p:ℂ)) quadrantVolume := by
    have id (p : ℝ × ℝ) : (f p:ℂ)=K p/(wt p:ℂ) := by
      have hn : (wt p:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (wp p)).ne'
      simp [K,hn]
    exact (ki.aemeasurable.div wtC.measurable.aemeasurable).aestronglyMeasurable.congr
      (ae_of_all _ fun p => (id p).symm)
  apply ki.norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable fm)
  filter_upwards with p
  simp only [K,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (wp p))]
  exact le_mul_of_one_le_right (abs_nonneg _) (wp p)

/-- Pointwise Fourier antisymmetry and a nonzero vacuum imply real-plane continuity,
without a global Borel measurability premise on the functional. -/
theorem eigen_continuous {α : ℝ} {f : ℝ × ℝ → ℝ}
    (eig : ∀ p : ℝ × ℝ,fourierContinuation (4*π*α) f ((p.1:ℂ),(p.2:ℂ))=(f p:ℂ))
    (vp : 0<(vacuumEvaluation α f).re) : Continuous f := by
  let A := 4*π*α
  let t := √(1-1/α)
  let F := fourierContinuation A f
  let v := (t:ℂ)*Complex.I
  have l1 : Integrable f quadrantVolume := by
    by_cases h : F (Complex.I,Complex.I)≠0
    · exact l1_of_imaginary (u:=1) (v:=1) (by simpa using h)
    by_cases k : F (v,Complex.I)≠0
    · exact l1_of_imaginary (u:=t) (v:=1) (by simpa [v] using k)
    by_cases l : F (v,v)≠0
    · exact l1_of_imaginary l
    change 0<(F (Complex.I,Complex.I)-2*F (v,Complex.I)+F (v,v)).re at vp
    simp [not_ne_iff.mp h,not_ne_iff.mp k,not_ne_iff.mp l] at vp
  have cf : Continuous (fun p : ℝ × ℝ => F ((p.1:ℂ),(p.2:ℂ))) := by
    unfold F fourierContinuation
    apply continuous_const.mul
    refine continuous_of_dominated (bound:=fun t => |f t|) ?_ ?_ l1.abs ?_
    · intro p
      have sm := Complex.continuous_ofReal.comp_aestronglyMeasurable l1.aestronglyMeasurable
      exact (sm.mul ((show Continuous (fun t : ℝ × ℝ => Complex.cos (((A*t.1:ℝ):ℂ)*(p.1:ℂ))) by fun_prop).aestronglyMeasurable)).mul
        ((show Continuous (fun t : ℝ × ℝ => Complex.cos (((A*t.2:ℝ):ℂ)*(p.2:ℂ))) by fun_prop).aestronglyMeasurable)
    · intro p
      filter_upwards with x
      have cs (a b : ℝ) : ‖Complex.cos ((a:ℂ)*(b:ℂ))‖≤1 := by
        rw [←Complex.ofReal_mul,←Complex.ofReal_cos,Complex.norm_real,Real.norm_eq_abs]
        exact abs_cos_le_one _
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (cs _ _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (cs _ _))
    · filter_upwards with t
      fun_prop
  have realval (p : ℝ × ℝ) : (F ((p.1:ℂ),(p.2:ℂ))).re=f p := congrArg Complex.re (eig p)
  exact (Complex.continuous_re.comp cf).congr (fun p => realval p)

end ModularTwelve
