import Ingoing
noncomputable section
namespace Treelabs.FreeOverlap
open Treelabs.SeedCharts Treelabs.Nagumo
set_option maxHeartbeats 1600000
private def plus (m a : Tensor) : Tensor := fun i j => m i j+a i j
private theorem detPull (z : Point) (a : Tensor) :
    det (pullTensor z a)=det (jac z)^2*det a := by simp only [det,pullTensor,tr2]; ring
private theorem plusPull (z : Point) (g a : Tensor) :
    pullTensor z (plus g a)=plus (pullTensor z g) (pullTensor z a) := by
  funext i j; simp only [plus,pullTensor,tr2]; ring
private theorem ratio (z : Point) (hu : t z≠0) (g a : Tensor) :
    det (pullTensor z a)/det (pullTensor z g)=det a/det g := by
  have hj : det (jac z)≠0 := by rw [jacobian_determinant _ hu]; exact div_ne_zero (by norm_num) (pow_ne_zero _ hu)
  rw [detPull,detPull,mul_div_mul_left _ _ (pow_ne_zero _ hj)]
def mean (g a : Tensor) := trace (prod2 (inverse g) a)
private theorem polar (g a : Tensor) :
    mean g a=(det (plus g a)-det g-det a)/det g := by
  simp [mean,trace,prod2,tr2,inverse,plus,det,div_eq_mul_inv]; ring
theorem meanPull (z : Point) (hu : t z≠0) (g a : Tensor) :
    mean (pullTensor z g) (pullTensor z a)=mean g a := by
  rw [polar,polar,← plusPull,sub_div,sub_div,ratio z hu,ratio z hu,ratio z hu]
  ring
private def tf (g a : Tensor) : Tensor := fun i j => prod2 (inverse g) a i j-mean g a/2*ident i j
private theorem tfDet (g a : Tensor) (hn : det g≠0) :
    det (tf g a)=det a/det g-(mean g a)^2/4 := by
  have adj : det (inverse g)=1/det g := by
    change (g 1 1/det g)*(g 0 0/det g)-(-g 0 1/det g)*(-g 1 0/det g)=1/det g
    field_simp [hn]; unfold det; ring
  have d := det_product (inverse g) a
  rw [adj] at d
  let m := prod2 (inverse g) a
  change det m=_ at d
  change _=det a/det g-(m 0 0+m 1 1)^2/4
  change (m 0 0-(m 0 0+m 1 1)/2*1)*(m 1 1-(m 0 0+m 1 1)/2*1)-
    (m 0 1-(m 0 0+m 1 1)/2*0)*(m 1 0-(m 0 0+m 1 1)/2*0)=_
  change m 0 0*m 1 1-m 0 1*m 1 0=1/det g*det a at d; linear_combination d
private theorem square (D : Tensor) (ht : trace D=0) (i j : I) :
    prod2 D D i j= -det D*ident i j := by
  change D 0 0+D 1 1=0 at ht
  have hh : D 1 1= -D 0 0 := by linear_combination ht
  fin_cases i <;> fin_cases j <;> simp [prod2,tr2,ident,det,hh] <;> ring
private theorem free_formula (n : Bool) (z : Point) (hz : det (h z)≠0) (s : ℂ) (i j : I) :
    let H := mean (h z) (areaSecond n z)
    let k := det (freeVelocity n z)
    freeMetric h (freeVelocity n) (s,z) i j=
      ((1-s*H-s^2*k)*h z i j+(2*s)*areaSecond n z i j)/(1+s^2*k) := by
  let D := freeVelocity n z
  have recovery :=  area_jet_recovery n z hz i j
  have e (a : I) := square D (free_velocity_trace n z) a j
  have sq : prod2 (h z) (prod2 D D) i j= -det D*h z i j := by
    simp only [prod2,tr2] at e ⊢
    rw [e 0,e 1]; fin_cases j <;> simp [ident] <;> ring
  rw [free_metric_fiber]
  change (_+s*_+s^2*prod2 (h z) (prod2 D D) i j)/_=_
  rw [sq]; apply congrArg (fun v : ℂ => v/(1+s^2*det D))
  change (mean (h z) (areaSecond n z)*h z i j+2*prod2 (h z) D i j)/2=areaSecond n z i j at recovery
  change h z i j+s*(2*prod2 (h z) D i j)+s^2*(-det D*h z i j)=_
  exact (show ∀ a b c H k : ℂ, (H*a+2*b)/2=c → a+s*(2*b)+s^2*(-k*a)=(1-s*H-s^2*k)*a+2*s*c by
    intro a b c H k eq; linear_combination 2*s*eq) _ _ _ _ _ recovery
private theorem nondeg (y : I → ℝ) : det (h (embed y))≠0 := by
  rw [regular_seed_determinant]
  exact pow_ne_zero _ (div_ne_zero (by norm_num) (pow_ne_zero _ (center_data y)))

/-- The actual free analytic collar metric obeys the tensor transition
law at every real angular overlap point and every radial parameter. -/
theorem free_metric_overlap (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) (s : ℂ) :
    let z := embed y
    pullTensor z (freeMetric h (freeVelocity (!n)) (s,invert z))=freeMetric h (freeVelocity n) (s,z) := by
  let z := embed y
  let z' := invert z
  have hg : pullTensor z (h z')=h z := by funext i j; exact seed_surface_overlap y hu i j
  have ha : pullTensor z (areaSecond (!n) z')=areaSecond n z := by
    funext i j; exact (prescribed_forms_overlap n y hu i j).1
  have h0 : det (h z)≠0 := nondeg y
  have h1 : det (h z')≠0 := by
    intro e; apply h0; rw [← hg,detPull,e,mul_zero]
  have hH := meanPull z hu (h z') (areaSecond (!n) z')
  rw [hg,ha] at hH
  have k : det (freeVelocity n z)=det (freeVelocity (!n) z') := by
    change det (tf (h z) (areaSecond n z))=det (tf (h z') (areaSecond (!n) z'))
    rw [tfDet _ _ h0,tfDet _ _ h1,hH,← hg,← ha,ratio z hu]
  let C := 1-s*mean (h z) (areaSecond n z)-s^2*det (freeVelocity n z)
  let V := 1+s^2*det (freeVelocity n z)
  have lin (m a : Tensor) (i j : I) :
      pullTensor z (fun k l => (C*m k l+2*s*a k l)/V) i j =
      (C*pullTensor z m i j+2*s*pullTensor z a i j)/V := by
    simp only [pullTensor,tr2,div_eq_mul_inv]; ring
  have form : freeMetric h (freeVelocity (!n)) (s,z')=
      fun i j => (C*h z' i j+2*s*areaSecond (!n) z' i j)/V := by
    funext i j; dsimp only [C,V]; rw [free_formula _ _ h1,hH,k]
  change pullTensor z (freeMetric h (freeVelocity (!n)) (s,z'))=_
  rw [form]; funext i j; rw [lin,hg,ha]; exact (free_formula n z h0 s i j).symm
end Treelabs.FreeOverlap
