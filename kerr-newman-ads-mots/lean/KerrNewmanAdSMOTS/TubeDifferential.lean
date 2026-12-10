module
public import KerrNewmanAdSMOTS.TubeCurvature
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import KerrNewmanAdSMOTS.HorizonDeformation
/-! First and second partials of smooth metric components from their
restrictions to coordinate slices. All comparisons are germ comparisons. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.TubeDifferential
open Filter
open scoped Topology ContDiff
abbrev V := Fin 4 → ℝ
def axis (i : Nat) : V := fun k => if k.val=i then 1 else 0
def proj (n : Nat) : V →L[ℝ] V := ContinuousLinearMap.pi (fun i =>
  if i.val<n then 0 else ContinuousLinearMap.proj i)
def coordD (f : V → ℝ) (i : Nat) (p : V) := fderiv ℝ f p (axis i)

theorem proj_axis {i n : Nat} (h : n ≤ i) : proj n (axis i)=axis i := by
  funext j; change (if j.val<n then (0:V →L[ℝ] ℝ) else ContinuousLinearMap.proj j) (axis i)=_
  by_cases b : j.val<n
  · simp [b,axis,show j.val≠i by omega]
  · simp [b]

theorem partial_congr {f g : V → ℝ} {p : V} (e : f =ᶠ[𝓝 p] g) (i : Nat) :
    coordD f i p=coordD g i p := congrArg (fun d : V →L[ℝ] ℝ => d (axis i)) e.fderiv_eq

theorem second_congr {f g : V → ℝ} {p : V} (e : f =ᶠ[𝓝 p] g) (i j : Nat) :
    coordD (coordD f j) i p=coordD (coordD g j) i p :=
  partial_congr (e.eventuallyEq_nhds.mono (fun _ h => partial_congr h j)) i

theorem partial_proj {f : V → ℝ} {p : V} {n i : Nat} (hi : n ≤ i)
    (hf : DifferentiableAt ℝ f (proj n p)) :
    coordD (f ∘ proj n) i p=coordD f i (proj n p) := by
  unfold coordD
  rw [fderiv_comp _ hf (proj n).differentiableAt,(proj n).fderiv,ContinuousLinearMap.comp_apply,proj_axis hi]

theorem partial_reg {f : V → ℝ} {p : V} (hf : ContDiffAt ℝ 2 f p) (i : Nat) :
    ContDiffAt ℝ 1 (coordD f i) p :=
  (hf.fderiv_right (by decide : 1+1 ≤ (2:ℕ∞ω))).clm_apply contDiffAt_const

theorem second_proj {f : V → ℝ} {n i j : Nat} (hi : n ≤ i) (hj : n ≤ j)
    (hf : ContDiffAt ℝ 2 f 0) :
    coordD (coordD (f ∘ proj n) j) i 0=coordD (coordD f j) i 0 := by
  have hp : Tendsto (proj n) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using ((proj n).continuous.continuousAt (x:=0)).tendsto
  have near := hp.eventually (hf.eventually (by decide))
  have eq : coordD (f ∘ proj n) j =ᶠ[𝓝 0] (coordD f j ∘ proj n) :=
    near.mono (fun _ h => partial_proj hj (h.differentiableAt (by decide)))
  have hd : DifferentiableAt ℝ (coordD f j) (proj n 0) := by
    rw [map_zero]; exact (partial_reg hf j).differentiableAt (by decide)
  rw [partial_congr eq,partial_proj hi hd,map_zero]

theorem second_swap {f : V → ℝ} (hf : ContDiffAt ℝ 2 f 0) (i j : Nat) :
    coordD (coordD f j) i 0=coordD (coordD f i) j 0 := by
  have dh := (hf.fderiv_right (by decide : 1+1 ≤ (2:ℕ∞ω))).differentiableAt (by decide)
  have term (k l : Nat) : coordD (coordD f l) k 0=fderiv ℝ (fderiv ℝ f) 0 (axis k) (axis l) := by
    unfold coordD
    rw [fderiv_clm_apply dh (differentiableAt_const _)]
    simp
  rw [term,term]
  exact hf.isSymmSndFDerivAt (by simp) _ _

theorem slice_first {f g : V → ℝ} {n i : Nat} (hi : n ≤ i) (hf : ContDiffAt ℝ 2 f 0)
    (eq : (f ∘ proj n) =ᶠ[𝓝 0] g) : coordD f i 0=coordD g i 0 := by
  have h := partial_proj (p:=0) hi (f:=f) (by simpa only [map_zero] using hf.differentiableAt (by decide))
  rw [map_zero] at h
  exact h.symm.trans (partial_congr eq i)

theorem slice_second {f g : V → ℝ} {n i j : Nat} (hi : n ≤ i) (hj : n ≤ j) (hf : ContDiffAt ℝ 2 f 0)
    (eq : (f ∘ proj n) =ᶠ[𝓝 0] g) : coordD (coordD f j) i 0=coordD (coordD g j) i 0 :=
  (second_proj hi hj hf).symm.trans (second_congr eq i j)

theorem of_height {f : ℝ → ℝ} {p : V} (hf : DifferentiableAt ℝ f (p 2)) (i : Nat) :
    coordD (fun y : V => f (y 2)) i p = (if i=2 then deriv f (p 2) else 0) := by
  let L : V →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have d := hf.hasDerivAt.hasFDerivAt.comp p L.hasFDerivAt
  change fderiv ℝ (f ∘ L) p (axis i)=_
  rw [d.fderiv]; simp [L,axis,eq_comm]

theorem second_height {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (i j : Nat) :
    coordD (coordD (fun y : V => f (y 2)) j) i 0 = if i=2 ∧ j=2 then deriv (deriv f) 0 else 0 := by
  have p : Tendsto (fun x : V => x 2) (𝓝 0) (𝓝 0) := (continuous_apply 2).continuousAt
  have near := p.eventually (hf.eventually (by decide))
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    have e := near.mono (fun y r => of_height (p:=y) (r.differentiableAt (by decide)) 2)
    simp only [ite_true] at e
    rw [partial_congr e,of_height (by simpa using (hf.derivWithin (by decide) : ContDiffAt ℝ 1 (deriv f) 0).differentiableAt (by decide))]
    rfl
  · by_cases j2 : j=2
    · subst j
      have e := near.mono (fun y r => of_height (p:=y) (r.differentiableAt (by decide)) 2)
      simp only [ite_true] at e
      rw [partial_congr e,of_height (by simpa using (hf.derivWithin (by decide) : ContDiffAt ℝ 1 (deriv f) 0).differentiableAt (by decide))]
      simp_all
    · have eq := near.mono (fun y r => of_height (p:=y) (r.differentiableAt (by decide)) j)
      simp only [j2, ite_false] at eq
      rw [partial_congr eq]; simp [coordD]

end KerrNewmanAdSMOTS.TubeDifferential
