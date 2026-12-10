module
public import KerrNewmanAdSMOTS.RadialSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Pullbacks of smooth invariant tensors in a Cartesian rotation chart.
The two regular metric coefficients agree at the pole, and the cross
coefficient and the axial component of a one-form vanish to the required
orders. All coefficient functions are smooth in squared radius at zero. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.PoleTensors
open Set RadialSmooth
open scoped ContDiff
abbrev Plane := ℝ × ℝ
abbrev Form := Plane →L[ℝ] ℝ
abbrev Tensor := Plane →L[ℝ] Form

def rotate (c s : ℝ) (p : Plane) : Plane := (c*p.1-s*p.2,s*p.1+c*p.2)
def ray (r : ℝ) : Plane := (r,0)
def ex : Plane := (1,0)
def ey : Plane := (0,1)

private theorem hc_ray : ContDiff ℝ ∞ ray := contDiff_id.prodMk contDiff_const

theorem odd_coeff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ r, f (-r) = -f r) :
    ∃ g, ContDiffOn ℝ ∞ g (Ici 0) ∧ ∀ r : ℝ, f r = r*g (r^2) := by
  obtain ⟨eq,ev⟩ := odd_quotient hf h
  obtain ⟨sm,val⟩ := even_in_square (divided_smooth hf) ev
  exact ⟨_,sm,fun r => (val r).symm ▸ eq r⟩

theorem even_zero_coeff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ r, f (-r)=f r)
    (hz : f 0 = 0) : ∃ g, ContDiffOn ℝ ∞ g (Ici 0) ∧ ∀ r : ℝ, f r = r^2*g (r^2) := by
  have eq (r : ℝ) : f r = r*divided f r := by rw [mul_divided hf,hz,sub_zero]
  have odd (r : ℝ) : divided f (-r) = -divided f r := by
    by_cases hr : r=0
    · subst r
      have h := odd_derivative_of_even he 0
      simp only [neg_zero] at h
      simp [divided,show deriv f 0 = 0 by linarith]
    · apply mul_left_cancel₀ hr
      linarith only [eq (-r),eq r,he r]
  obtain ⟨g,gg,eg⟩ := odd_coeff (divided_smooth hf) odd
  exact ⟨g,gg,fun r => by rw [eq,eg]; ring⟩

theorem scalar_coeff (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ c s, c^2+s^2=1 → ∀ p, f (rotate c s p) = f p) :
    ∃ h, ContDiffOn ℝ ∞ h (Ici 0) ∧ ∀ p : Plane, f p = h (p.1^2+p.2^2) := by
  let g := f ∘ ray
  have ev (r : ℝ) : g (-r)=g r := by simpa [g,ray,rotate] using inv (-1) 0 (by norm_num) (ray r)
  obtain ⟨sm,eq⟩ := even_in_square (hf.comp hc_ray) ev
  refine ⟨_,sm,?_⟩
  rintro ⟨x,y⟩
  let r := Real.sqrt (x^2+y^2)
  have sq : r^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  rw [← sq,eq]
  by_cases hz : r=0
  · have x0 : x=0 := by rw [hz] at sq; nlinarith [sq_nonneg y]
    have y0 : y=0 := by rw [hz] at sq; nlinarith [sq_nonneg x]
    change f (x,y)=f (r,0); rw [x0,y0,hz]
  · have hu : (x/r)^2+(y/r)^2=1 := by field_simp; linarith only [sq]
    have rot : rotate (x/r) (y/r) (ray r) = (x,y) := by simp [rotate,ray,hz]
    exact rot ▸ inv _ _ hu (ray r)

theorem form_coeff (form : Plane → Form) (hf : ContDiff ℝ ∞ form)
    (inv : ∀ c s, c^2+s^2=1 → ∀ p v, form (rotate c s p) (rotate c s v) = form p v) :
    ∃ U V : ℝ → ℝ, ContDiffOn ℝ ∞ U (Ici 0) ∧ ContDiffOn ℝ ∞ V (Ici 0) ∧
      ∀ r : ℝ, form (ray r) ex = r*U (r^2) ∧ form (ray r) (r • ey) = r^2*V (r^2) := by
  have minus (p : Plane) : rotate (-1) 0 p = -p := by ext <;> simp [rotate]
  have parity (v : Plane) (r : ℝ) : form (ray (-r)) v = -form (ray r) v := by
    have h := inv (-1) 0 (by norm_num) (ray r) v
    rw [minus,minus,show -(ray r)=ray (-r) by ext <;> simp [ray],map_neg] at h
    linarith
  have smooth (v : Plane) : ContDiff ℝ ∞ (fun r => form (ray r) v) := (hf.comp hc_ray).clm_apply contDiff_const
  obtain ⟨U,hu,eu⟩ := odd_coeff (smooth ex) (parity ex)
  obtain ⟨V,hv,ev⟩ := odd_coeff (smooth ey) (parity ey)
  refine ⟨U,V,hu,hv,fun r => ⟨eu r,?_⟩⟩
  rw [map_smul,smul_eq_mul,ev]; ring

theorem metric_coeff (q : Plane → Tensor) (hf : ContDiff ℝ ∞ q)
    (sym : ∀ p v w, q p v w = q p w v)
    (inv : ∀ c s, c^2+s^2=1 → ∀ p v w, q (rotate c s p) (rotate c s v) (rotate c s w) = q p v w) :
    ∃ H A C : ℝ → ℝ, ContDiffOn ℝ ∞ H (Ici 0) ∧ ContDiffOn ℝ ∞ A (Ici 0) ∧
      ContDiffOn ℝ ∞ C (Ici 0) ∧ ∀ r : ℝ,
      q (ray r) ex ex = H (r^2)+r^2*A (r^2) ∧
      q (ray r) ex ey = r^2*C (r^2) ∧ q (ray r) ey ey = H (r^2) := by
  have smooth (v w : Plane) : ContDiff ℝ ∞ (fun r => q (ray r) v w) :=
    ((hf.comp hc_ray).clm_apply contDiff_const).clm_apply contDiff_const
  have minus (p : Plane) : rotate (-1) 0 p = -p := by ext <;> simp [rotate]
  have ev (v w : Plane) (r : ℝ) : q (ray (-r)) v w = q (ray r) v w := by
    simpa only [minus,show -(ray r)=ray (-r) by ext <;> simp [ray],map_neg,
      neg_apply,neg_neg] using inv (-1) 0 (by norm_num) (ray r) v w
  have ix : rotate 0 1 ex=ey := by simp [rotate,ex,ey]
  have iy : rotate 0 1 ey=-ex := by ext <;> simp [rotate,ex,ey]
  have origin : rotate 0 1 (ray 0)=ray 0 := by simp [rotate,ray]
  have iso := inv 0 1 (by norm_num) (ray 0) ex ex
  rw [origin,ix] at iso
  have cross := inv 0 1 (by norm_num) (ray 0) ex ey
  rw [origin,ix,iy,map_neg,sym _ ey ex] at cross
  obtain ⟨hH,eh⟩ := even_in_square (smooth ey ey) (ev ey ey)
  obtain ⟨A,hA,ea⟩ := even_zero_coeff ((smooth ex ex).sub (smooth ey ey))
    (fun r => by rw [ev,ev]) (by linarith only [iso])
  obtain ⟨C,hC,ec⟩ := even_zero_coeff (smooth ex ey) (ev ex ey) (by linarith only [cross])
  refine ⟨_,A,C,hH,hA,hC,fun r => ⟨?_,ec r,(eh r).symm⟩⟩
  have h := ea r
  change q (ray r) ex ex - q (ray r) ey ey = _ at h
  linarith only [h,eh r]

end KerrNewmanAdSMOTS.PoleTensors
