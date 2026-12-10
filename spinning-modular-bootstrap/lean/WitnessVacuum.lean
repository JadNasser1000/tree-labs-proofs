import WitnessFourier
import AngularKernels

namespace ModularTwelve
open MeasureTheory Real Set

/-- Virasoro vacuum in the source energy, including both null descendants. -/
noncomputable def spinVacWeight (α E : ℝ) :=
  radialI (4*π*√(E*(2*α)))-2*radialI (4*π*√(E*(2*α-1)))+
    radialI (4*π*√(E*(2*α-2)))

private theorem spin_chiral_mean {α : ℝ} (ha : 2≤α) (r : ℝ) :
    (∫ θ in (0:ℝ)..2*π,vacuumChiral α (r*cos θ)*vacuumChiral α (r*sin θ))=
      2*π*spinVacWeight α (α*r^2) := by
  let A := 4*π*α
  let u := A*r
  let v := u*√(1-1/α)
  have ap : 0<α := by linarith
  have sqv := Real.sq_sqrt (show 0≤1-1/α by rw [sub_nonneg,div_le_one ap]; linarith)
  have chi (x : ℝ) : vacuumChiral α (r*x)=cosh (u*x)-cosh (v*x) := by
    unfold vacuumChiral chiral; dsimp [u,v,A]; ring_nf
  let H := fun a b θ : ℝ => cosh (a*cos θ)*cosh (b*sin θ)
  have ii (a b : ℝ) := (show Continuous (H a b) by dsimp [H]; fun_prop).intervalIntegrable (μ:=volume) 0 (2*π)
  have eq (θ : ℝ) : vacuumChiral α (r*cos θ)*vacuumChiral α (r*sin θ) =
      H u u θ-H v u θ-H u v θ+H v v θ := by rw [chi,chi]; dsimp only [H]; ring
  have mean (a b : ℝ) : (∫ θ in (0:ℝ)..2*π,H a b θ)=radialI (√(a^2+b^2))*(2*π) :=
    (div_eq_iff (by positivity)).mp (angular_chiral_product a b)
  have conv (n a b : ℝ) 
      (hs : a^2+b^2=(4*π)^2*((α*r^2)*(2*α-n))) :
      √(a^2+b^2)=4*π*√((α*r^2)*(2*α-n)) := by
    rw [hs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  have E0 : √(u^2+u^2)=4*π*√((α*r^2)*(2*α)) := by
    simpa only [sub_zero] using conv 0 u u (by dsimp [u,A]; ring)
  have E1 : √(u^2+v^2)=4*π*√((α*r^2)*(2*α-1)) := by
    apply conv 1 u v
    simp only [v,mul_pow,sqv,u,A]
    field_simp; ring
  have E2 : √(v^2+v^2)=4*π*√((α*r^2)*(2*α-2)) := by
    apply conv 2 v v
    simp only [v,mul_pow,sqv,u,A]
    field_simp; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add (((ii u u).sub (ii v u)).sub (ii u v)) (ii v v),
    intervalIntegral.integral_sub ((ii u u).sub (ii v u)) (ii u v),
    intervalIntegral.integral_sub (ii u u) (ii v u)]
  simp only [mean,add_comm (v^2) (u^2),E0,E1,E2,spinVacWeight]
  ring

/-- The signed daughter-vacuum pairing is exactly the one in the spinless energy
variable, with its sign, all three Bessel weights and the factor 2π. -/
theorem spin_vacuum_transfer {α : ℝ} (ha : 2≤α) {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    (ht : SpinlessTail α g) :
    (vacuumEvaluation α (fun z => g (spinEnergy α z))).re =
      -(2*π)*(∫ E in Ioi (0:ℝ),g E*spinVacWeight α E) := by
  have ap : 0<α := by linarith
  let A := 4*π*α
  let W := fun p : ℝ × ℝ => vacuumChiral α p.1*vacuumChiral α p.2
  let f := fun p : ℝ × ℝ => g (spinEnergy α p)*W p
  have gc' := spin_energy_continuous ap.le gc
  have cw : Continuous W := by unfold W vacuumChiral chiral; fun_prop
  have cf : Continuous f := gc'.mul cw
  have cabs (x : ℝ) : vacuumChiral α (|x|)=vacuumChiral α x := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h),vacuumChiral,chiral]
  have even (x y : ℝ) : f (|x|,|y|)=f (x,y) := by simp only [f,spinEnergy,sq_abs,W,cabs]
  have major (x : ℝ) : |vacuumChiral α x|≤exp (A*|x|) := by
    rw [abs_of_nonneg (physical_chiral_nonneg ha x)]
    apply (sub_le_self _ (cosh_pos _).le).trans
    have e := cosh_add_sinh (A*|x|)
    have non := sinh_nonneg_iff.mpr (show 0≤A*|x| by dsimp [A]; positivity)
    have cb : cosh (A*x)=cosh (A*|x|) := by
      conv_lhs => rw [←cosh_abs (A*x),abs_mul,abs_of_nonneg (show 0≤A by dsimp [A]; positivity)]
    change cosh (A*x)≤_
    rw [cb]; linarith only [e,non]
  have hi : Integrable f := spin_test_integrable ap gc ht cw (fun p => by
    change |vacuumChiral α p.1*vacuumChiral α p.2| ≤ exp (A*(|p.1|+|p.2|))
    rw [abs_mul,mul_add,exp_add]
    exact mul_le_mul (major _) (major _) (abs_nonneg _) (exp_pos _).le)
  have mean (r : ℝ) (_hr : 0<r) : (∫ θ in (0:ℝ)..2*π,f (r*cos θ,r*sin θ))=
      2*π*(g (α*r^2)*spinVacWeight α (α*r^2)) := by
    have energy (θ : ℝ) : spinEnergy α (r*cos θ,r*sin θ)=α*r^2 := by
      unfold spinEnergy; simp only [mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
    simp only [f,energy,W]
    rw [intervalIntegral.integral_const_mul,spin_chiral_mean ha r]; ring
  have P := even_plane_to_energy ap f cf hi even (fun E => g E*spinVacWeight α E) mean
  have symm (p : ℝ × ℝ) : g (spinEnergy α p.swap)=g (spinEnergy α p) := by simp [spinEnergy,add_comm]
  rw [fourier_vacuum_crossing ha (show 0<π/8 by positivity) gc'.measurable symm (spin_quadrant_margin ap gc ht)]
  change -(2*A/π)*(∫ p,f p ∂quadrantVolume)=_
  rw [quadrantVolume,P,←mul_assoc]
  congr 1
  dsimp only [A]; field_simp
end ModularTwelve
