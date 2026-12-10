import WitnessPolar

namespace ModularTwelve
open MeasureTheory Real Set

/-- J₀ on real arguments, in the real form of the circular-integral representation. -/
noncomputable def spinJ (u : ℝ) := (∫ θ in (0:ℝ)..2*π, cos (u*cos θ))/(2*π)

theorem spin_cosine_rotation (a b : ℝ) :
    (∫ θ in (0:ℝ)..2*π,cos (a*cos θ+b*sin θ))=2*π*spinJ (√(a^2+b^2)) := by
  let z : ℂ := ⟨a,b⟩
  have zn : ‖z‖=√(a^2+b^2) := by rw [Complex.norm_def]; simp [Complex.normSq_apply,z,pow_two]
  by_cases h : z=0
  · have ha := congrArg Complex.re h
    have hb := congrArg Complex.im h
    simp only [z,Complex.zero_re,Complex.zero_im] at ha hb
    simp [ha,hb,spinJ,pi_ne_zero]
  have hn : ‖z‖≠0 := (norm_pos_iff.mpr h).ne'
  have eq (θ : ℝ) : a*cos θ+b*sin θ = ‖z‖*cos (θ-z.arg) := by
    rw [cos_sub,Complex.cos_arg h,Complex.sin_arg]
    change _ = ‖z‖*(cos θ*(a/‖z‖)+sin θ*(b/‖z‖))
    field_simp
  let K := fun θ : ℝ => cos (‖z‖*cos θ)
  have per : Function.Periodic K (2*π) := fun θ => by simp [K]
  simp_rw [eq]
  rw [←zn]
  change (∫ θ in (0:ℝ)..2*π,K (θ-z.arg))=2*π*((∫ θ in (0:ℝ)..2*π,K θ)/(2*π))
  rw [intervalIntegral.integral_comp_sub_right]
  have H := per.intervalIntegral_add_eq (-z.arg) 0
  simp only [zero_add,sub_eq_add_neg,add_comm (2*π) (-z.arg)] at *
  rw [H]
  field_simp

theorem spin_cosine_product (a b : ℝ) :
    (∫ θ in (0:ℝ)..2*π,cos (a*cos θ)*cos (b*sin θ))=2*π*spinJ (√(a^2+b^2)) := by
  let G := fun (v θ : ℝ) => cos (a*cos θ+v*sin θ)
  have ii (v : ℝ) := (show Continuous (G v) by unfold G; fun_prop).intervalIntegrable (μ:=volume) 0 (2*π)
  have eq (θ : ℝ) : cos (a*cos θ)*cos (b*sin θ)=(G b θ+G (-b) θ)/2 := by
    simp only [G,neg_mul,cos_add,cos_neg,sin_neg]; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (ii b) (ii (-b))]
  dsimp only [G]
  rw [spin_cosine_rotation,spin_cosine_rotation,neg_sq]
  ring

/-- Radialization of an even product kernel, including the physical Fourier normalization. -/
theorem spin_product_integral {α : ℝ} (ha : 0<α) (g k j : ℝ → ℝ) (u v : ℝ)
    (gc : ContinuousOn g (Ici 0)) (kc : Continuous k) (ke : ∀ x,k (-x)=k x)
    (km : ∀ a b : ℝ,(∫ θ in (0:ℝ)..2*π,k (a*cos θ)*k (b*sin θ))=2*π*j (√(a^2+b^2)))
    (hi : Integrable (fun p : ℝ × ℝ => g (spinEnergy α p)*(k (u*p.1)*k (v*p.2)))) :
    (2*(4*π*α)/π)*(∫ p : ℝ × ℝ,g (spinEnergy α p)*(k (u*p.1)*k (v*p.2))
      ∂((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ))))) =
      2*π*(∫ E in Ioi (0:ℝ),g E*j (√((E/α)*(u^2+v^2)))) := by
  let f := fun p : ℝ × ℝ => g (spinEnergy α p)*(k (u*p.1)*k (v*p.2))
  have cont : Continuous f := by
    have c := gc.comp_continuous (f:=spinEnergy α) (by unfold spinEnergy; fun_prop)
      (fun p => show 0≤α*(p.1^2+p.2^2) by positivity)
    exact c.mul ((kc.comp (by fun_prop)).mul (kc.comp (by fun_prop)))
  have ev (a x : ℝ) : k (a*|x|)=k (a*x) := by
    rcases le_or_gt 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx,mul_neg,ke]
  have even (x y : ℝ) : f (|x|,|y|)=f (x,y) := by simp [f,spinEnergy,sq_abs,ev]
  let G := fun E => g E*j (√((E/α)*(u^2+v^2)))
  have mean (r : ℝ) (_hr : 0<r) : (∫ θ in (0:ℝ)..2*π,f (r*cos θ,r*sin θ))=2*π*G (α*r^2) := by
    have energy (θ : ℝ) : spinEnergy α (r*cos θ,r*sin θ)=α*r^2 := by
      unfold spinEnergy; simp only [mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
    simp only [f,energy,←mul_assoc u,←mul_assoc v]
    rw [intervalIntegral.integral_const_mul,km]
    dsimp only [G]
    rw [mul_div_cancel_left₀ _ ha.ne',show (u*r)^2+(v*r)^2=r^2*(u^2+v^2) by ring]
    ring
  rw [even_plane_to_energy ha f cont hi even G mean]
  rw [←mul_assoc,show 2*(4*π*α)/π*(π/(4*α))=2*π by field_simp]
end ModularTwelve
