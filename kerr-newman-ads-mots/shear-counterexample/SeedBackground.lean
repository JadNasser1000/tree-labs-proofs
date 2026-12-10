import SeedData
import AnalyticCollar

noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Nagumo Treelabs.Cauchy Treelabs.CollarProgram
set_option maxHeartbeats 2000000
abbrev JField := Cylinder → ℂ

/-- Determinant-preserving rational extension of the free conformal metric.
For trace-free D, det(I+sD)=1+s²det(D). -/
def freeMetric (h0 D0 : Point → Tensor) (p : Cylinder) (i j : I) :=
  let P := fun a b => ident a b + p.1 * D0 p.2 a b
  prod2 (h0 p.2) (prod2 P P) i j / (1+p.1^2*det (D0 p.2))

private theorem prod_ident (a : Tensor) (i j : I) : prod2 a ident i j = a i j := by
  fin_cases i <;> fin_cases j <;> simp [prod2,tr2,ident]

theorem freeMetric_zero (h0 D0 : Point → Tensor) (z : Point) :
    freeMetric h0 D0 (0,z) = h0 z := by
  funext i j; simp [freeMetric,prod_ident,show prod2 ident ident = ident by funext i j; exact prod_ident _ _ _]

theorem det_product (a b : Tensor) : det (prod2 a b) = det a * det b := by
  dsimp [prod2,det,tr2]; ring

theorem freeMetric_determinant (h0 D0 : Point → Tensor) (p : Cylinder)
    (ht : trace (D0 p.2) = 0) (hn : 1+p.1^2*det (D0 p.2) ≠ 0) :
    det (freeMetric h0 D0 p) = det (h0 p.2) := by
  let P := fun a b => ident a b + p.1*D0 p.2 a b
  have he : det P = 1+p.1^2*det (D0 p.2) := by
    simp [P,det,ident]
    unfold trace at ht
    linear_combination p.1*ht
  have h := det_product (h0 p.2) (prod2 P P)
  rw [det_product P P,he] at h
  change (_ / _)*(_ / _) - (_ / _)*(_ / _) = _
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div]
  apply (div_eq_iff (mul_ne_zero hn hn)).2
  exact h

def tangD (i : I) (F : JField) (p : Cylinder) := fderiv ℂ F p ((0:ℂ),axis i)
def radialD (F : JField) (p : Cylinder) := fderiv ℂ F p ((1:ℂ),(0:Point))
def ga (g : Cylinder → Tensor) (p : Cylinder) (k a b : I) :=
  tr2 fun l => inverse (g p) k l *
    (tangD a (fun q => g q l b) p + tangD b (fun q => g q l a) p -
     tangD l (fun q => g q a b) p)/2
def leafScalar (g : Cylinder → Tensor) (p : Cylinder) :=
  tr2 fun a => tr2 fun b => inverse (g p) a b * tr2 (fun k =>
    tangD k (fun q => ga g q k a b) p - tangD b (fun q => ga g q k a k) p +
    tr2 (fun l => ga g p k k l*ga g p l a b - ga g p k b l*ga g p l a k))

def background (h0 D0 T0 : Point → Tensor) : Background where
  metric i j := fun p => freeMetric h0 D0 p i j
  inv i j := fun p => inverse (freeMetric h0 D0 p) i j
  conn k i j := fun p => ga (freeMetric h0 D0) p k i j
  scalar := leafScalar (freeMetric h0 D0)
  velocity i j := fun p => tr2 (fun k => inverse (freeMetric h0 D0 p) i k *
    radialD (fun q => freeMetric h0 D0 q k j) p)/2
  tangential i j := fun p => T0 p.2 i j
  cosmological := -3

def AnalyticBackground (d : Background) (p : Cylinder) : Prop :=
  (∀ i j, AnalyticAt ℂ (d.metric i j) p) ∧ (∀ i j, AnalyticAt ℂ (d.inv i j) p) ∧
  (∀ k i j, AnalyticAt ℂ (d.conn k i j) p) ∧ AnalyticAt ℂ d.scalar p ∧
  (∀ i j, AnalyticAt ℂ (d.velocity i j) p) ∧ (∀ i j, AnalyticAt ℂ (d.tangential i j) p)

private theorem tdiff_analytic (i : I) {F : JField} {p : Cylinder} (h : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (tangD i F) p :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0:ℂ),axis i)).analyticAt _).comp h.fderiv

theorem background_analytic (h0 D0 T0 : Point → Tensor) (z : Point)
    (hh : ∀ i j, AnalyticAt ℂ (fun w => h0 w i j) z)
    (hD : ∀ i j, AnalyticAt ℂ (fun w => D0 w i j) z)
    (hT : ∀ i j, AnalyticAt ℂ (fun w => T0 w i j) z) (hdet : det (h0 z) ≠ 0) :
    AnalyticBackground (background h0 D0 T0) (0,z) := by
  have hsnd : AnalyticAt ℂ (fun p : Cylinder => p.2) (0,z) := (ContinuousLinearMap.snd ℂ ℂ Point).analyticAt _
  have ht : AnalyticAt ℂ (fun p : Cylinder => p.1) (0,z) := (ContinuousLinearMap.fst ℂ ℂ Point).analyticAt _
  have hhl (i j : I) := (hh i j).comp hsnd
  have hDl (i j : I) := (hD i j).comp hsnd
  let g := freeMetric h0 D0
  have hg (i j : I) : AnalyticAt ℂ (fun p => g p i j) (0,z) := by
    dsimp only [g,freeMetric,prod2,tr2,det]
    fun_prop (disch := norm_num)
  have hn : det (g (0,z)) ≠ 0 := by simpa only [g,freeMetric_zero] using hdet
  have hgi (i j : I) : AnalyticAt ℂ (fun p => inverse (g p) i j) (0,z) := by
    unfold inverse det; split_ifs <;> fun_prop (disch := exact hn)
  have hdg (i j k : I) := tdiff_analytic k (hg i j)
  have hΓ (k i j : I) : AnalyticAt ℂ (fun p => ga g p k i j) (0,z) := by unfold ga tr2; fun_prop
  have hdΓ (i k a b : I) := tdiff_analytic i (hΓ k a b)
  have hder (i j : I) : AnalyticAt ℂ (radialD (fun p => g p i j)) (0,z) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1:ℂ),(0:Point))).analyticAt _).comp (hg i j).fderiv
  refine ⟨hg,hgi,hΓ,?_,?_,fun i j => (hT i j).comp (g := fun w => T0 w i j) (f := fun p : Cylinder => p.2) hsnd⟩
  · change AnalyticAt ℂ (leafScalar g) _
    unfold leafScalar tr2; fun_prop
  · intro i j
    change AnalyticAt ℂ (fun p => tr2 (fun k => inverse (g p) i k * radialD (fun q => g q k j) p)/2) _
    unfold tr2; fun_prop

end Treelabs.SeedCharts
