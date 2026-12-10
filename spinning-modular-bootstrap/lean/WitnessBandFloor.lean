import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace ModularTwelve
open Real Set MeasureTheory

/-- The continuum cell interaction from the far-band product estimate (F.37). -/
noncomputable def cellInteraction (u : ℝ) :=
  -2*(∫ v in (-(1/2):ℝ)..3/2,log |u-v|)

private noncomputable def entropy (u : ℝ) := 4-2*(u+1/2)*log (u+1/2)-2*(3/2-u)*log (3/2-u)

theorem cell_interaction_formula (u : ℝ) : cellInteraction u=entropy u := by
  unfold cellInteraction entropy
  simp only [Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_left,integral_log]
  rw [show u-3/2= -(3/2-u) by ring,Real.log_neg_eq_log]
  ring_nf

private theorem log_ratio {v : ℝ} (hv : v∈Icc 0 (1/2:ℝ)) :
    2*v≤log (1+v)-log (1-v) := by
  let f (x : ℝ) := log (1+x)-log (1-x)-2*x
  have df {x : ℝ} (hx : x∈Icc 0 (1/2:ℝ)) :
      HasDerivAt f ((1+x)⁻¹+(1-x)⁻¹-2) x := by
    have l : 0<1+x := by linarith only [hx.1]
    have r : 0<1-x := by linarith only [hx.2]
    convert (((((hasDerivAt_id x).const_add 1).log l.ne').sub
      (((hasDerivAt_id x).const_sub 1).log r.ne')).sub ((hasDerivAt_id x).const_mul 2)) using 1
    · ext y; dsimp [f]
    · dsimp; ring
  have m : MonotoneOn f (Icc 0 (1/2:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun x hx => (df hx).continuousAt.continuousWithinAt)
      (fun x hx => (df (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have b := interior_subset hx
    have l : 0<1+x := by linarith only [b.1]
    have r : 0<1-x := by linarith only [b.2]
    field_simp [l.ne',r.ne']
    nlinarith only [sq_nonneg x]
  have H := m (show (0:ℝ)∈Icc 0 (1/2:ℝ) by constructor <;> norm_num) hv hv.1
  simp only [f,add_zero,sub_zero,log_one,mul_zero] at H
  linarith

private theorem entropy_floor {u : ℝ} (hu : u∈Icc 0 (1/2:ℝ)) :
    entropy 0+2*u*(1-u)≤entropy u := by
  let f (x : ℝ) := entropy x-2*x*(1-x)
  have df {x : ℝ} (hx : x∈Icc 0 (1/2:ℝ)) :
      HasDerivAt f (2*(log (3/2-x)-log (x+1/2))-2*(1-2*x)) x := by
    have l : 0<x+1/2 := by linarith only [hx.1]
    have r : 0<3/2-x := by linarith only [hx.2]
    have L := (hasDerivAt_id x).add_const (1/2)
    have R := (hasDerivAt_id x).const_sub (3/2)
    have left := (L.const_mul 2).mul (L.log l.ne')
    have right := (R.const_mul 2).mul (R.log r.ne')
    have last := ((hasDerivAt_id x).const_mul 2).mul ((hasDerivAt_id x).const_sub 1)
    have D := ((((hasDerivAt_const x (4:ℝ)).sub left).sub right).sub last)
    convert D using 1
    · ext y; dsimp [f,entropy]
    · simp only [id_eq]
      rw [mul_assoc 2 (x+1/2),mul_one_div_cancel l.ne',mul_assoc 2 (3/2-x),show (3/2-x)*(-1/(3/2-x))=(-1:ℝ) by rw [neg_div,mul_neg,mul_one_div_cancel r.ne']]
      ring
  have m : MonotoneOn f (Icc 0 (1/2:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun x hx => (df hx).continuousAt.continuousWithinAt)
      (fun x hx => (df (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have b := interior_subset hx
    have H := log_ratio (v:=1/2-x) (by constructor <;> linarith only [b.1,b.2])
    rw [show (1:ℝ)+(1/2-x)=3/2-x by ring,show (1:ℝ)-(1/2-x)=x+1/2 by ring] at H
    linarith
  have H := m (show (0:ℝ)∈Icc 0 (1/2:ℝ) by constructor <;> norm_num) hu hu.1
  dsimp [f] at H
  linarith

private theorem polynomial_floor {u : ℝ} (hu : u∈Icc 0 (1/2:ℝ)) :
    1≤(1+(100/9:ℝ)*u^2)*(1-u)^2*(1+2*u*(1-u)) := by
  have u1 : 0≤1-u := by linarith only [hu.2]
  let P := (1-u)^2*(1+2*u*(1-u))
  have key : 5-6*u+2*u^2≤(100/9:ℝ)*P := by
    by_cases low : u≤1/4
    · have b := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) (by linarith : 3/4≤1-u) 2
      have cp : (1-u)^2≤P := le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [mul_nonneg hu.1 u1])
      nlinarith only [b,cp,mul_nonneg hu.1 (sub_nonneg.mpr (show u≤3 by linarith only [hu.2]))]
    · have hi : 1/4≤u := le_of_not_ge low
      have b := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (by linarith only [hu.2] : 1/2≤1-u) 2
      have g : 3/8≤2*u*(1-u) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (show u≤3/4 by linarith only [hu.2]))]
      have v : 5-6*u+2*u^2≤29/8 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (show u≤11/4 by linarith only [hu.2]))]
      have prod := mul_le_mul b (add_le_add (le_refl (1:ℝ)) g) (by norm_num : (0:ℝ)≤1+3/8) (sq_nonneg _)
      dsimp only [P]; nlinarith only [v,prod]
  have K := mul_le_mul_of_nonneg_right key (sq_nonneg u)
  dsimp [P] at K
  linarith only [K]

private theorem half_cell_floor {u η : ℝ} (hu : u∈Icc 0 (1/2:ℝ)) (he : 0<η) (e3 : η≤3/10) :
    log (η^2)+log (1+η^2)+entropy 0≤log (u^2+η^2)+log ((1-u)^2+η^2)+entropy u := by
  have u1 : 0<1-u := by linarith only [hu.2]
  have en : 0<η^2 := sq_pos_of_pos he
  let a := 2*u*(1-u)
  have a0 : 0≤a := by exact mul_nonneg (mul_nonneg (by norm_num) hu.1) u1.le
  have ext : 1+a≤exp a := by simpa [add_comm] using Real.add_one_le_exp a
  have p := polynomial_floor hu
  have l : 1+(100/9:ℝ)*u^2≤(u^2+η^2)/η^2 := by
    apply (le_div_iff₀ en).2
    have small := pow_le_pow_left₀ he.le e3 2
    nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg u)]
  have r : (1-u)^2≤((1-u)^2+η^2)/(1+η^2) := by
    apply (le_div_iff₀ (by positivity)).2
    have us := pow_le_pow_left₀ u1.le (by linarith only [hu.1] : 1-u≤1) 2
    nlinarith only [mul_le_mul_of_nonneg_right us en.le]
  have prod := mul_le_mul (mul_le_mul l r (sq_nonneg _) (by positivity)) ext (by linarith only [a0] : 0≤1+a)
    (mul_nonneg (div_nonneg (by positivity) en.le) (by positivity))
  have b := log_le_log (by norm_num : (0:ℝ)<1) (p.trans prod)
  rw [log_one,Real.log_mul (by positivity) (exp_pos _).ne',Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) en.ne',Real.log_div (by positivity) (by positivity),Real.log_exp] at b
  have I := entropy_floor hu
  dsimp only [a] at b
  linarith

/-- A certificate-free continuum inequality for the logarithmic profile used in (F.37).
The minimum is attained at the endpoints for every detuning through 0.3. -/
theorem far_band_cell_min {η u : ℝ} (he : 0<η) (e3 : η≤3/10) (hu : u∈Icc 0 1) :
    log (η^2)+log (1+η^2)+cellInteraction 0≤
      log (u^2+η^2)+log ((1-u)^2+η^2)+cellInteraction u := by
  rw [cell_interaction_formula,cell_interaction_formula]
  by_cases mid : u≤1/2
  · exact half_cell_floor ⟨hu.1,mid⟩ he e3
  · have b := half_cell_floor (u:=1-u) (η:=η) ⟨sub_nonneg.mpr hu.2,by linarith⟩ he e3
    rw [show 1-(1-u)=u by ring] at b
    have sym : entropy (1-u)=entropy u := by unfold entropy; rw [show 1-u+1/2=3/2-u by ring,show 3/2-(1-u)=u+1/2 by ring]; ring
    rw [sym] at b; linarith

theorem far_band_cell_floor {η u : ℝ} (he : 0<η) (e3 : η≤3/10) (hu : u∈Icc 0 1) :
    2*log η+log (1+η^2)+3476/1000≤log (u^2+η^2)+log ((1-u)^2+η^2)+cellInteraction u := by
  have b := far_band_cell_min he e3 hu
  rw [Real.log_pow,cell_interaction_formula] at b
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤131/250) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have bound : log (27/16:ℝ)≤131/250 := (Real.log_le_iff_le_exp (by norm_num)).2 (by linarith only [e])
  have eq : entropy 0=4-log (27/16:ℝ) := by
    unfold entropy
    rw [show (27:ℝ)/16=3^3/2^4 by norm_num,Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
    norm_num only [zero_add,sub_zero,Real.log_div,Real.log_one]
    ring
  norm_num only [Nat.cast_ofNat] at b
  linarith only [b,eq,bound]
end ModularTwelve

