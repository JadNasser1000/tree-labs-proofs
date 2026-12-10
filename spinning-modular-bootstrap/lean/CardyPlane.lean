import ShiftTransport

namespace ModularTwelve
open Real MeasureTheory Set
open scoped ENNReal

noncomputable def planeWeight (α : ℝ) (p : ℝ × ℝ) :=
  ENNReal.ofReal (vacuumChiral α p.1)*ENNReal.ofReal (vacuumChiral α p.2)
noncomputable def cardyPlane (α : ℝ) (B D : Set ℝ) :=
  (volume.restrict (B ×ˢ D)).withDensity (planeWeight α)
noncomputable def coordinateShift (α n m : ℝ) (p : ℝ × ℝ) :=
  (shiftedRadius α n p.1,shiftedRadius α m p.2)

theorem cardy_plane_integral (α : ℝ) (B D : Set ℝ) (U : ℝ × ℝ → ℝ≥0∞) (hU : Measurable U) :
    (∫⁻ p,U p ∂cardyPlane α B D)=rectangleCardyMass α B D U := by
  have hm : Measurable (planeWeight α) := by unfold planeWeight vacuumChiral chiral; fun_prop
  unfold cardyPlane
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hU]
  rw [show (volume : Measure (ℝ × ℝ))=volume.prod volume from rfl,setLIntegral_prod _ (hm.mul hU).aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ y in D,_) = (∫⁻ y in D,U (x,y)*ENNReal.ofReal (vacuumChiral α y))*ENNReal.ofReal (vacuumChiral α x)
  rw [←lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  dsimp [planeWeight]
  ring

theorem coordinate_shift_mass {α n m c d : ℝ} (hα : 2≤α) (hn : 0≤n) (hm : 0≤m)
    (hc : 0≤c) (hd : 0≤d) {B D : Set ℝ} (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hb : B⊆Ioi 0) (hD0 : D⊆Ioi 0) (h1 : ∀ t∈B,shiftJacobian α n t≤c)
    (h2 : ∀ t∈D,shiftJacobian α m t≤d) (U : ℝ × ℝ → ℝ≥0∞) (hU : Measurable U) :
    (∫⁻ p,U (coordinateShift α n m p) ∂cardyPlane α B D) ≤
      (ENNReal.ofReal c*ENNReal.ofReal d)*(∫⁻ p,U p ∂cardyPlane α (Ioi 0) (Ioi 0)) := by
  rw [cardy_plane_integral α B D (fun p => U (coordinateShift α n m p)) (hU.comp (by unfold coordinateShift shiftedRadius; fun_prop)),
    cardy_plane_integral _ _ _ _ hU]
  exact rectangle_shift_bound hα hn hm hc hd hB hD hb hD0 h1 h2 U

theorem shift_exterior_mass {α r n m : ℝ} (hα : 2≤α) (hn : 0≤n) (hm : 0≤m)
    (U : ℝ × ℝ → ℝ≥0∞) (hU : Measurable U) :
    let E := {p | ¬inDisk r p}
    let μ := cardyPlane α (Ioi 0) (Ioi 0)
    (∫⁻ p in E,U (coordinateShift α n m p) ∂μ) ≤ ∫⁻ p in E,U p ∂μ := by
  let E := {p | ¬inDisk r p}
  let μ := cardyPlane α (Ioi 0) (Ioi 0)
  have me : MeasurableSet E := (measurableSet_le (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const).compl
  have hα0 : 0<α := by linarith
  have stable (p : ℝ × ℝ) (hp : p∈E) : coordinateShift α n m p∈E := by
    change ¬ (shiftedRadius α n p.1)^2+(shiftedRadius α m p.2)^2≤2*r^2
    change ¬p.1^2+p.2^2≤2*r^2 at hp
    simp only [shiftedRadius,Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg hn hα0.le)),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg hm hα0.le))]
    linarith [div_nonneg hn hα0.le,div_nonneg hm hα0.le]
  have bound := coordinate_shift_mass hα hn hm zero_le_one zero_le_one measurableSet_Ioi measurableSet_Ioi
    (Subset.rfl (s:=Ioi 0)) (Subset.rfl (s:=Ioi 0))
    (fun t ht => shift_jacobian_le_one hα hn ht) (fun t ht => shift_jacobian_le_one hα hm ht)
    (E.indicator U) (hU.indicator me)
  simp only [ENNReal.ofReal_one,one_mul,lintegral_indicator me] at bound
  apply le_trans _ bound
  rw [←lintegral_indicator me]
  apply lintegral_mono
  intro p
  by_cases hp : p∈E
  · simp [hp,stable p hp]
  · simp [hp]

noncomputable def mixedDifference (α : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  f p-f (shiftedRadius α 1 p.1,p.2)-f (p.1,shiftedRadius α 1 p.2)+f (coordinateShift α 1 1 p)

/-- Fourfold exterior bound for the manuscript's actual mixed finite difference. -/
theorem exterior_difference_mass {α r : ℝ} (hα : 2≤α)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    let E := {p | ¬inDisk r p}
    let μ := cardyPlane α (Ioi 0) (Ioi 0)
    (∫⁻ p in E,ENNReal.ofReal |mixedDifference α f p| ∂μ) ≤
      4*(∫⁻ p in E,ENNReal.ofReal |f p| ∂μ) := by
  let E := {p | ¬inDisk r p}
  let μ := cardyPlane α (Ioi 0) (Ioi 0)
  let U := fun p => ENNReal.ofReal |f p|
  let V := fun (n m : ℝ) p => U (coordinateShift α n m p)
  have vm (n m : ℝ) : Measurable (V n m) := (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)).comp
    (by unfold coordinateShift shiftedRadius; fun_prop)
  have supp : ∀ᵐ p ∂μ.restrict E, p∈(Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := by
    apply ae_restrict_of_ae
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have B : (∫⁻ p in E,ENNReal.ofReal |mixedDifference α f p| ∂μ) ≤
      ∫⁻ p in E,U p+V 1 0 p+V 0 1 p+V 1 1 p ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [supp] with p hp
    let z := shiftedRadius α 1 p.1
    let w := shiftedRadius α 1 p.2
    have x0 : shiftedRadius α 0 p.1=p.1 := by simp [shiftedRadius,Real.sqrt_sq hp.1.le]
    have y0 : shiftedRadius α 0 p.2=p.2 := by simp [shiftedRadius,Real.sqrt_sq hp.2.le]
    change ENNReal.ofReal |f p-f (z,p.2)-f (p.1,w)+f (z,w)| ≤ _
    dsimp only [U,V,coordinateShift]
    rw [x0,y0,←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ←ENNReal.ofReal_add (by positivity) (abs_nonneg _),←ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change |f p-f (z,p.2)-f (p.1,w)+f (z,w)| ≤ |f p| + |f (z,p.2)| + |f (p.1,w)| + |f (z,w)|
    simp only [sub_eq_add_neg]
    calc
      _ ≤ |(f p + -f (z,p.2)) + -f (p.1,w)| + |f (z,w)| := abs_add_le ..
      _ ≤ _ := by
        linarith only [abs_add_le (f p + -f (z,p.2)) (-f (p.1,w)), abs_add_le (f p) (-f (z,p.2)),
          abs_neg (f (p.1,w)),abs_neg (f (z,p.2))]
  have um : Measurable U := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)
  have H (n m : ℝ) (hn : 0≤n) (hm : 0≤m) := shift_exterior_mass (r:=r) hα hn hm U um
  rw [lintegral_add_left (f:=fun p => U p+V 1 0 p+V 0 1 p) ((um.add (vm 1 0)).add (vm 0 1)),
    lintegral_add_left (f:=fun p => U p+V 1 0 p) (um.add (vm 1 0)),
    lintegral_add_left um] at B
  exact B.trans ((add_le_add (add_le_add (add_le_add le_rfl (H 1 0 zero_le_one le_rfl))
    (H 0 1 le_rfl zero_le_one)) (H 1 1 zero_le_one zero_le_one)).trans_eq (by ring))

end ModularTwelve
