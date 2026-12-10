import KernelOrder

namespace ModularTwelve.Cut
open Real Set Filter MeasureTheory
open scoped Topology

noncomputable def retained (q l r x y : ℝ) :=
  if y∈Icc l r then (0:ℝ) else kernel q x y
noncomputable def potential (q l r x : ℝ) :=
  ∫ y in Ioi spinEdge,density y*retained q l r x y

theorem retained_range {q : ℝ} (hq : q∈Ico 0 1) (l r x y : ℝ) :
    0≤retained q l r x y ∧ retained q l r x y≤2*smoothLoss q 0 := by
  have M := smooth_loss_nonnegative hq 0
  unfold retained; split_ifs
  · exact ⟨le_rfl,by linarith only [M]⟩
  · exact ⟨kernel_nonnegative hq _ _,by dsimp [kernel]; linarith only [loss_cap hq (x-y),loss_cap hq (x+y)]⟩

theorem retained_integrable {q x : ℝ} (hx : spinEdge≤x) (hq : q∈Ico 0 1) (l r : ℝ) :
    IntegrableOn (fun y => density y*retained q l r x y) (Ioi spinEdge) := by
  have eq (y : ℝ) : density y*retained q l r x y=(Icc l r)ᶜ.indicator (fun y => density y*kernel q x y) y := by
    simp only [retained,Set.indicator_apply,mem_compl_iff]; split_ifs <;> simp_all
  simp_rw [eq]
  exact (smooth_band_integrable hx hq).indicator measurableSet_Icc.compl

theorem split_hole {q x l r : ℝ} (el : spinEdge<l)
    (hi : IntegrableOn (fun y => density y*kernel q x y) (Ioi spinEdge)) :
    potential q l r x+(∫ y in Icc l r,density y*kernel q x y) =
      (∫ y in Ioi spinEdge,density y*kernel q x y) := by
  let H := Icc l r
  let f := fun y => density y*kernel q x y
  have f1 : Integrable (H.indicator f) (volume.restrict (Ioi spinEdge)) := hi.indicator measurableSet_Icc
  have f2 : Integrable (Hᶜ.indicator f) (volume.restrict (Ioi spinEdge)) := hi.indicator measurableSet_Icc.compl
  have del : potential q l r x=∫ y in Ioi spinEdge,Hᶜ.indicator f y := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _; simp only [retained,Set.indicator_apply,mem_compl_iff,H,f]; split_ifs <;> simp_all
  have sub : H⊆Ioi spinEdge := fun _ hy => el.trans_le hy.1
  have ins : (∫ y in Ioi spinEdge,H.indicator f y)=∫ y in H,f y := by
    rw [setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr sub]
  rw [del,←ins,←integral_add f2 f1]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _; simp only [Set.indicator_apply,mem_compl_iff]; split_ifs <;> simp_all [f]

theorem potential_le_full {q x : ℝ} (hx : spinEdge≤x) (hq : q∈Ico 0 1) (l r : ℝ) :
    potential q l r x≤(2*π/3)*x := by
  rw [←singular_band_mass hx]
  apply integral_mono_ae (retained_integrable hx hq l r) (singular_band_integrable hx)
  have null (z : ℝ) : ∀ᵐ y : ℝ ∂volume,y∉({z}:Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [ae_restrict_of_ae (null x),ae_restrict_of_ae (null (-x)),ae_restrict_mem (μ:=volume) (s:=Ioi spinEdge) measurableSet_Ioi] with y yn ym hy
  apply mul_le_mul_of_nonneg_left _ (density_bounds (le_of_lt hy)).1
  have a := smooth_loss_order hq (show x-y≠0 from fun h => yn (show y=x by linarith only [h]))
  have b := smooth_loss_order hq (show x+y≠0 from fun h => ym (show y= -x by linarith only [h]))
  unfold retained; split_ifs
  · exact (kernel_nonnegative hq _ _).trans (add_le_add a.2 b.2)
  · exact add_le_add a.2 b.2

/-- Off the deleted interval, its full influence is at most its length times
a finite bound independent of the observation energy and of the detuning. -/
theorem far_hole_loss {p w₀ z : ℝ} (we : spinEdge<p-w₀) (wz : p+w₀<z) (wp : 0<w₀) :
    ∃ C : ℝ,0<C ∧ ∀ w : ℝ,0<w → w≤w₀ → ∀ q : ℝ,q∈Ico 0 1 → ∀ x : ℝ,z≤x →
      (∫ y in Icc (p-w) (p+w),density y*kernel q x y)≤C*w*x := by
  let B := (2/3:ℝ)*(p+w₀)*(smoothLoss 1 (z-(p+w₀))+smoothLoss 1 (z+(p-w₀)))
  have edge : 0<spinEdge := half_pos critical_slit_value.1
  have zp : 0<z := by linarith only [edge,we,wz,wp]
  have bn : 0≤B := mul_nonneg (by nlinarith only [we,edge,wp] : 0≤(2/3:ℝ)*(p+w₀))
    (add_nonneg (singular_loss_nonneg _) (singular_loss_nonneg _))
  refine ⟨2*(B+1)/z,by positivity,?_⟩
  intro w w0 ww q hq x hx
  let H := Icc (p-w) (p+w)
  have he : H⊆Ioi spinEdge := fun y hy => by change spinEdge<y; linarith only [hy.1,ww,we]
  have xe : spinEdge≤x := by linarith only [we,wz,wp,hx]
  have P := setIntegral_mono_on ((smooth_band_integrable xe hq).mono_set he)
    (integrableOn_const (C:=B) (measure_Icc_lt_top.ne)) (s:=H) measurableSet_Icc (fun y hy => ?_)
  · rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith only [w0] : p-w≤p+w),smul_eq_mul] at P
    have t := mul_le_mul_of_nonneg_right ((le_div_iff₀ zp).mpr (by linarith only [hx] : 1*z≤x)) (mul_nonneg w0.le (show 0≤2*(B+1) by positivity))
    dsimp only [H] at P; nlinarith only [P,t,show x/z*(w*(2*(B+1)))=2*(B+1)/z*w*x by ring,mul_nonneg w0.le (show 0≤(1:ℝ) by norm_num)]
  · have yp : spinEdge≤y := (show spinEdge<y from he hy).le
    have a : z-(p+w₀)≤x-y := by linarith only [hx,hy.2,ww]
    have b : z+(p-w₀)≤x+y := by linarith only [hx,hy.1,ww]
    have ap : 0<z-(p+w₀) := sub_pos.mpr wz
    have bp : 0<z+(p-w₀) := by linarith only [zp,we,edge]
    apply mul_le_mul ((density_bounds yp).2.trans (mul_le_mul_of_nonneg_left (by linarith only [hy.2,ww]) (by norm_num : (0:ℝ)≤2/3)))
      (add_le_add ((smooth_loss_order hq (ap.trans_le a).ne').2.trans (singular_antitone ap a))
        ((smooth_loss_order hq (bp.trans_le b).ne').2.trans (singular_antitone bp b)))
      (kernel_nonnegative hq _ _) (by nlinarith only [edge,we,wp])

/-- On the center half of the removed interval the logarithmic singularity
gives a lower bound larger than its length by an unbounded factor. -/
theorem near_hole_loss {p w₀ w x : ℝ} (we : spinEdge<p-w₀) (w0 : 0<w) (ww : w≤w₀)
    (xx : x∈Icc (p-w/2) (p+w/2)) :
    (2*w)*((2/3)*(p-w₀-spinEdge))*smoothLoss 1 (2*w)≤
      ∫ y in Icc (p-w) (p+w),density y*kernel 1 x y := by
  let H := Icc (p-w) (p+w)
  let B := ((2/3)*(p-w₀-spinEdge))*smoothLoss 1 (2*w)
  have he : H⊆Ioi spinEdge := fun y hy => by change spinEdge<y; linarith only [hy.1,ww,we]
  have xe : spinEdge≤x := by linarith only [xx.1,ww,we,w0]
  have A := integral_mono_ae (μ:=volume.restrict H) (f:=fun _ : ℝ => B) (g:=fun y => density y*kernel 1 x y) (show IntegrableOn (fun _ : ℝ => B) H volume from integrableOn_const (measure_Icc_lt_top.ne))
    ((singular_band_integrable xe).mono_set he) (by
      have atom : ∀ᵐ y : ℝ ∂volume,y∉({x}:Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton _)
      filter_upwards [ae_restrict_of_ae atom,ae_restrict_mem (μ:=volume) (s:=H) measurableSet_Icc] with y n hy
      have yn : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr (show x≠y from fun e => n e.symm))
      have dist : |x-y|≤2*w := abs_le.mpr ⟨by linarith only [hy.2,xx.1,w0],by linarith only [hy.1,xx.2,w0]⟩
      have b := singular_antitone yn dist
      rw [smooth_loss_abs] at b
      apply mul_le_mul (mul_le_mul_of_nonneg_left ((by linarith only [hy.1,ww] : p-w₀-spinEdge≤y-spinEdge).trans (inverse_bounds (show spinEdge≤y from (show spinEdge<y from he hy).le)).1) (by norm_num : (0:ℝ)≤2/3))
        (b.trans (le_add_of_nonneg_right (singular_loss_nonneg _))) (singular_loss_nonneg _) (density_bounds (le_of_lt (he hy))).1)
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith only [w0] : p-w≤p+w),smul_eq_mul] at A
  dsimp only [H,B] at A; exact (by ring : (2*w)*((2/3)*(p-w₀-spinEdge))*smoothLoss 1 (2*w)=(p+w-(p-w))*(((2/3)*(p-w₀-spinEdge))*smoothLoss 1 (2*w))).trans_le A

end ModularTwelve.Cut
