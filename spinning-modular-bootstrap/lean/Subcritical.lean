import FirstMoment
import CompactPotential

namespace ModularTwelve
open Real Set MeasureTheory

noncomputable def criticalSlit := (2/π)*log (1+√2)
noncomputable def slitHeight (s m : ℝ) := √((cosh (π*s)-cosh (π*m))/(cosh (π*m)+1))
noncomputable def slitPotential (s m : ℝ) := -2*(∫ x in Ioi s,x*slitKernel m s x)

theorem critical_slit_value : 0<criticalSlit ∧ sinh (π*criticalSlit/2)=1 := by
  have hp : (0:ℝ)<√2 := by positivity
  have he : π*criticalSlit/2=log (1+√2) := by unfold criticalSlit; field_simp
  constructor
  · unfold criticalSlit
    exact mul_pos (by positivity) (Real.log_pos (by linarith))
  · rw [he,sinh_eq,exp_neg,Real.exp_log (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

private theorem order {m s : ℝ} (hm : 0≤m) (h : m<s) : cosh (π*m)<cosh (π*s) :=
  cosh_strictMonoOn (mul_nonneg pi_pos.le hm) (mul_nonneg pi_pos.le (hm.trans h.le))
    (mul_lt_mul_of_pos_left h pi_pos)

/-- The sharp comparison at the physical center with absolutely integrable boundary data. -/
theorem physical_subcritical_potential {m s : ℝ} (hm : 0≤m) (hms : m<s) (hs : s≤criticalSlit) :
    IntegrableOn (fun x => x*slitKernel m s x) (Ioi s) ∧
      slitPotential s m + 2*m ≤ (8/π^2)*slitHeight s m*log (sinh (π*s/2)) := by
  let a := sinh (π*s/2)
  let q := cosh (π*s/2)
  let v := cosh (π*s)
  let c := cosh (π*m)
  let b := slitHeight s m
  have hq : 0<q := cosh_pos _
  have ha : 0<a := sinh_pos_iff.2 (by have := hm.trans_lt hms; positivity)
  have hc : 1≤c := one_le_cosh _
  have hcv : c<v := order hm hms
  have hD : 0<c+1 := by linarith
  have hb : 0<b := sqrt_pos.2 (div_pos (sub_pos.mpr hcv) hD)
  have hbs : b^2=(v-c)/(c+1) := sq_sqrt (div_nonneg (sub_nonneg.mpr hcv.le) hD.le)
  have hq2 : q^2=1+a^2 := by linarith [show q^2-a^2=1 from cosh_sq_sub_sinh_sq _]
  have hv : v=q^2+a^2 := by
    rw [←Real.cosh_two_mul,show 2*(π*s/2)=π*s by ring]
  have hbA : b≤a := by
    have h := (eq_div_iff hD.ne').1 hbs
    nlinarith only [h, hv,hq2, hc, mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hc),hb,ha,sq_nonneg (b-a),
      mul_nonneg (sub_nonneg.mpr (le_of_lt hb)) (le_of_lt ha)] 
  have ha1 : a≤1 := by
    rw [←critical_slit_value.2]
    apply sinh_le_sinh.2
    gcongr
  have cp := compact_subcritical_potential ha hq hq2 hb hbA (hbA.trans ha1)
  have center := hyperbolic_potential_coordinate s m hm
  have ct : (c-v)/(c+1) = -(b^2) := by rw [hbs]; ring
  change log (q+√(a^2+(c-v)/(c+1)))-log (1-(c-v)/(c+1))/2=π*m/2 at center
  rw [ct,sub_neg_eq_add,←sub_eq_add_neg] at center
  rw [center] at cp
  obtain ⟨mi,moment⟩ := physical_first_moment hm hms
  change π/2*(∫ x in Ioi s,x*slitKernel m s x) = 2*b/π*(∫ y in (0:ℝ)..1,Utip a q y/(b^2+y^2)) at moment
  rw [←moment] at cp
  refine ⟨mi,?_⟩
  change -2*(∫ x in Ioi s,x*slitKernel m s x)+2*m ≤ 8/π^2*b*log a
  have H := mul_le_mul_of_nonneg_left cp (show 0≤4/π by positivity)
  convert H using 1 <;> field_simp <;> ring

noncomputable def lossConstant := (4/π)*√(π*sinh (π*criticalSlit/4)/(cosh (π*criticalSlit)+1))

theorem loss_constant_pos : 0<lossConstant := by
  have hs := critical_slit_value.1
  have h : 0<sinh (π*criticalSlit/4) := sinh_pos_iff.2 (by positivity)
  unfold lossConstant
  positivity

/-- Uniform negative potential loss, including the center m=0, up to the critical slit. -/
theorem uniform_physical_loss {m s : ℝ} (hm : 0≤m) (hms : m<s)
    (hlo : criticalSlit/2≤s) (hhi : s≤criticalSlit) :
    slitPotential s m+2*m ≤ -lossConstant*(criticalSlit-s)*√(s-m) := by
  let T := criticalSlit
  let k := π*sinh (π*T/4)/(cosh (π*T)+1)
  let a := sinh (π*s/2)
  let b := slitHeight s m
  have hT : 0<T := critical_slit_value.1
  have hs : 0<s := hm.trans_lt hms
  have hD : 0<cosh (π*m)+1 := by positivity
  have hDT : 0<cosh (π*T)+1 := by positivity
  have ha : 0<a := sinh_pos_iff.2 (by positivity)
  have hk0 : 0<sinh (π*T/4) := sinh_pos_iff.2 (by positivity)
  have hk : 0<k := div_pos (mul_pos pi_pos hk0) hDT
  have hd : 0≤s-m := sub_nonneg.mpr hms.le
  have hl : π*T/4≤π*(s+m)/2 := by nlinarith only [mul_le_mul_of_nonneg_left hlo pi_pos.le, mul_nonneg pi_pos.le hm]
  have h1 := Real.sinh_le_sinh.2 hl
  have h2 := Real.self_le_sinh_iff.2 (show 0≤π*(s-m)/2 by positivity)
  have hp := mul_le_mul h1 h2 (show 0≤π*(s-m)/2 by positivity) (hk0.le.trans h1)
  have hcos : cosh (π*s)-cosh (π*m) = 2*sinh (π*(s+m)/2)*sinh (π*(s-m)/2) := by
    let u := π*(s+m)/2
    let v := π*(s-m)/2
    rw [show π*s=u+v by dsimp [u,v]; ring,show π*m=u-v by dsimp [u,v]; ring,cosh_add,cosh_sub]
    dsimp [u,v]; ring
  have hdle : cosh (π*m)+1 ≤ cosh (π*T)+1 := by
    have := order hm (lt_of_lt_of_le hms hhi : m<T)
    linarith
  have kn : k*(s-m)≤(cosh (π*s)-cosh (π*m))/(cosh (π*m)+1) := by
    calc
      _ = (π*sinh (π*T/4)*(s-m))/(cosh (π*T)+1) := by dsimp [k]; ring
      _ ≤ (π*sinh (π*T/4)*(s-m))/(cosh (π*m)+1) := by gcongr
      _ ≤ _ := by apply div_le_div_of_nonneg_right _ hD.le; rw [hcos]; linarith only [hp]
  have blow : √k*√(s-m)≤b := by simpa only [b,slitHeight,Real.sqrt_mul hk.le] using Real.sqrt_le_sqrt kn
  have slope := Real.sinh_sub_id_strictMono.monotone (show π*s/2≤π*T/2 by gcongr)
  change a-π*s/2≤sinh (π*criticalSlit/2)-π*T/2 at slope
  rw [critical_slit_value.2] at slope
  have lga : π/2*(T-s) ≤ -log a := by linarith only [slope, Real.log_le_sub_one_of_pos ha]
  have lpos : 0≤π/2*(T-s) := mul_nonneg (by positivity) (sub_nonneg.mpr hhi)
  have low := mul_le_mul blow lga lpos (Real.sqrt_nonneg _)
  have H := (physical_subcritical_potential hm hms hhi).2
  change slitPotential s m+2*m ≤ 8/π^2*b*log a at H
  refine H.trans ?_
  change 8/π^2*b*log a ≤ -((4/π)*√k)*(T-s)*√(s-m)
  have G := mul_le_mul_of_nonneg_left low (show 0≤8/π^2 by positivity)
  have eq : 8/π^2*(√k*√(s-m)*(π/2*(T-s))) = (4/π)*√k*(T-s)*√(s-m) := by field_simp; ring
  rw [eq] at G
  linarith only [G]

end ModularTwelve
