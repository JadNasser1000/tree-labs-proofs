import LogMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace ModularTwelve
open Real Set Filter
open scoped Topology BigOperators

private theorem from_zero {f f' : ℝ → ℝ} (df : ∀ z, HasDerivAt f (f' z) z)
    (hf : ∀ z, 0 ≤ z → 0 ≤ f' z) (z : ℝ) (hz : 0 ≤ z) : f 0 ≤ f z := by
  have mono : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici 0) (fun x _ => (df x).continuousAt.continuousWithinAt)
    (fun x _ => (df x).hasDerivWithinAt) (fun x hx => hf x (interior_subset hx))
  exact mono (show (0:ℝ) ∈ Ici 0 by simp) hz hz

theorem sinh_le_mul_cosh {z : ℝ} (hz : 0≤z) : sinh z ≤ z*cosh z := by
  have diff (x : ℝ) : HasDerivAt (fun t : ℝ => t*cosh t-sinh t) (x*sinh x) x := by
    convert ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
    · rfl
    · simp only [id_eq,one_mul]; ring
  simpa using from_zero diff (fun x hx => mul_nonneg hx (sinh_nonneg_iff.mpr hx)) z hz

/-- Uniform rational majorant for the loss in one odd Fourier mode. -/
theorem reciprocal_sinh_defect {z : ℝ} (hz : 0<z) :
    0 ≤ 1/z - 1/sinh z ∧ 1/z - 1/sinh z ≤ 4*z/(1+z)^2 := by
  have sp := sinh_pos_iff.mpr hz
  have SC := sinh_le_mul_cosh hz.le
  have CS : cosh z-1 ≤ z*sinh z := by
    have diff (x : ℝ) : HasDerivAt (fun t : ℝ => t*sinh t-cosh t) (x*cosh x) x := by
      convert ((hasDerivAt_id x).mul (hasDerivAt_sinh x)).sub (hasDerivAt_cosh x) using 1
      · rfl
      · simp only [id_eq,one_mul]; ring
    have := from_zero diff (fun x hx => mul_nonneg hx (cosh_pos x).le) z hz.le
    simp only [sinh_zero,zero_mul,cosh_zero,zero_sub] at this
    linarith
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le hz (self_le_sinh_iff.mpr hz.le))
  · rcases le_total z 1 with small|large
    · have h : 1/z-1/sinh z ≤ z := by
        rw [div_sub_div _ _ hz.ne' sp.ne',div_le_iff₀ (mul_pos hz sp)]
        nlinarith only [SC,mul_le_mul_of_nonneg_left CS hz.le]
      apply h.trans
      apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).2
      exact (mul_le_mul_of_nonneg_left (show (1+z)^2≤4 by nlinarith only [mul_nonneg (sub_nonneg.mpr small) (show 0≤3+z by linarith)]) hz.le).trans_eq (mul_comm z 4)
    · apply (sub_le_self _ (one_div_nonneg.mpr sp.le)).trans
      rw [div_le_div_iff₀ hz (sq_pos_of_pos (by linarith))]
      nlinarith only [mul_nonneg (sub_nonneg.mpr large) (show 0≤3*z+1 by linarith)]

private def oddMode (n : ℕ) : ℝ := 2*(n:ℝ)+1
private theorem odd_pos (n : ℕ) : 0<oddMode n := by unfold oddMode; positivity

private noncomputable def reciprocalStep (a : ℝ) (n : ℕ) := 1/(1+a*(2*(n:ℝ)))
private noncomputable def modeLoss (a : ℝ) (n : ℕ) :=
  (1/(a*oddMode n)-1/sinh (a*oddMode n))/oddMode n

private theorem loss_step {a : ℝ} (ha : 0<a) (n : ℕ) :
    0 ≤ modeLoss a n ∧ modeLoss a n ≤ 2*(reciprocalStep a n-reciprocalStep a (n+1)) := by
  have m := odd_pos n
  have D := reciprocal_sinh_defect (mul_pos ha m)
  refine ⟨div_nonneg D.1 m.le,?_⟩
  apply (div_le_div_of_nonneg_right D.2 m.le).trans
  unfold reciprocalStep
  push_cast
  have ap : 0<1+a*(2*(n:ℝ)) := by positivity
  have bp : 0<1+a*(2*((n:ℝ)+1)) := by positivity
  have cp : 0<1+a*oddMode n := by positivity
  rw [div_sub_div _ _ ap.ne' bp.ne']
  field_simp
  dsimp only [oddMode]
  nlinarith only [mul_nonneg ha.le (sq_nonneg a)]

private theorem partial_loss {a : ℝ} (ha : 0<a) (N : ℕ) :
    ∑ n ∈ Finset.range N, modeLoss a n ≤ 2*(1-reciprocalStep a N) := by
  induction N with
  | zero => simp [reciprocalStep]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih,(loss_step ha N).2]

private theorem total_loss {a : ℝ} (ha : 0<a) :
    Summable (modeLoss a) ∧ ∑' n, modeLoss a n ≤ 2 := by
  have bound (N : ℕ) : ∑ n ∈ Finset.range N,modeLoss a n ≤ 2 := by
    have p : 0 ≤ reciprocalStep a N := by dsimp [reciprocalStep]; positivity
    linarith only [partial_loss ha N,p]
  exact ⟨summable_of_sum_range_le (fun n => (loss_step ha n).1) bound,
    Real.tsum_le_of_sum_range_le (fun n => (loss_step ha n).1) bound⟩

private theorem odd_basel : HasSum (fun n : ℕ => 1/(2*(n:ℝ)+1)^2) (π^2/8) := by
  let f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2
  have total : HasSum f (π^2/6) := hasSum_zeta_two
  have even : HasSum (fun n : ℕ => f (2*n)) ((1/4)*(π^2/6)) := by
    apply (total.mul_left (1/4:ℝ)).congr_fun
    intro n
    dsimp [f]; push_cast; rw [mul_pow,mul_comm _ ((n:ℝ)^2),div_mul_eq_div_div]; ring
  have inj : Function.Injective (fun n : ℕ => 2*n+1) := fun n m h => by dsimp only at h; omega
  have odd := (total.summable.comp_injective inj).hasSum
  have unique := total.unique (even.even_add_odd odd)
  change π^2/6=(1/4)*(π^2/6)+∑' n : ℕ,f (2*n+1) at unique
  change HasSum (fun n : ℕ => f (2*n+1)) (∑' n : ℕ,f (2*n+1)) at odd
  have val : (∑' n : ℕ,f (2*n+1))=π^2/8 := by linarith only [unique]
  rw [val] at odd
  simpa [f] using odd

/-- The odd exponential expansion reproduces the real logarithm at every positive
displacement. -/
private theorem mass_expansion {s : ℝ} (sp : 0<s) :
    HasSum (fun n => (4/oddMode n)*exp (-π*oddMode n*s)) (-log (limitingSitePair s)) := by
  let z := exp (-π*s)
  have zp : 0<z := exp_pos _
  have z1 : z<1 := exp_lt_one_iff.mpr (by nlinarith only [mul_pos pi_pos sp])
  have H := (hasSum_log_sub_log_of_abs_lt_one (show |z|<1 by rwa [abs_of_pos zp])).mul_left 2
  have V : 2*(log (1+z)-log (1-z))= -log (limitingSitePair s) := by
    unfold limitingSitePair
    rw [abs_of_pos sp]
    change _= -log (((1-z)/(1+z))^2)
    rw [Real.log_pow,Real.log_div (sub_pos.mpr z1).ne' (by positivity)]
    ring
  rw [←V]
  apply H.congr_fun
  intro n
  change (4/oddMode n)*exp (-π*oddMode n*s)=2*(2*(1/(2*(n:ℝ)+1))*exp (-π*s)^(2*n+1))
  rw [←Real.exp_nat_mul]; dsimp only [oddMode]; push_cast; ring_nf

private theorem geom_midpoint {z : ℝ} (hz : 0<z) :
    HasSum (fun j : ℕ => exp (-z*(2*(j:ℝ)+1))) (1/(2*sinh z)) := by
  have flip := hasSum_geometric_of_lt_one (exp_pos (-(2*z))).le
    (exp_lt_one_iff.mpr (by linarith only [hz]))
  have G := flip.mul_left (exp (-z))
  have v : exp (-z)*(1-exp (-(2*z)))⁻¹=1/(2*sinh z) := by
    have ep := exp_pos z
    have large : 1<exp z := one_lt_exp_iff.mpr hz
    rw [show -(2*z)=(-z)+(-z) by ring,exp_add,sinh_eq,exp_neg]
    field_simp

  rw [←v]
  apply G.congr_fun
  intro j
  rw [←exp_nat_mul,←exp_add]; congr 1; ring

/-- The full midpoint lattice has the exact critical coefficient with at most
eight units of additive logarithmic loss, independently of the mesh. -/
theorem midpoint_log_mass {h : ℝ} (hp : 0<h) :
    Summable (fun j : ℕ => -log (limitingSitePair (((j:ℝ)+1/2)*h))) ∧
    π/h-8 ≤ 2*∑' j : ℕ, -log (limitingSitePair (((j:ℝ)+1/2)*h)) := by
  let a := π*h/2
  have ap : 0<a := by unfold a; positivity
  let M (n j : ℕ) := (4/oddMode n)*exp (-π*oddMode n*(((j:ℝ)+1/2)*h))
  let U (n : ℕ) := 1/(a*oddMode n^2)
  let S (n : ℕ) := 1/(oddMode n*sinh (a*oddMode n))
  have UH : HasSum U (π^2/(8*a)) := by
    convert odd_basel.mul_left (1/a) using 1
    · funext n; dsimp only [U,oddMode]; rw [one_div,mul_inv_rev]; ring
    · ring
  have idn (n : ℕ) : U n-modeLoss a n=S n := by
    dsimp only [U,S,modeLoss]
    have m := odd_pos n
    have sp := sinh_pos_iff.mpr (mul_pos ap m)
    field_simp; ring
  have SH := UH.sub (total_loss ap).1.hasSum
  have sh : HasSum S (π^2/(8*a)-∑' n,modeLoss a n) := SH.congr_fun (fun n => (idn n).symm)
  have col (n : ℕ) : HasSum (M n) (2*S n) := by
    have g := (geom_midpoint (mul_pos ap (odd_pos n))).mul_left (4/oddMode n)
    have val : (4/oddMode n)*(1/(2*sinh (a*oddMode n)))=2*S n := by dsimp [S]; ring
    rw [←val]; apply g.congr_fun
    intro j; dsimp only [M,a]; congr 2; ring
  have row (j : ℕ) : HasSum (fun n => M n j) (-log (limitingSitePair (((j:ℝ)+1/2)*h))) :=
    mass_expansion (mul_pos (by positivity) hp)
  have nonneg : 0 ≤ Function.uncurry M := fun p => mul_nonneg
    (div_nonneg (by norm_num) (odd_pos _).le) (exp_pos _).le
  have joint : Summable (Function.uncurry M) := by
    apply (summable_prod_of_nonneg nonneg).2
    refine ⟨fun n => (col n).summable,?_⟩
    simpa only [Function.uncurry_apply_pair,(col _).tsum_eq] using (sh.mul_left 2).summable
  have eq := joint.tsum_comm
  simp_rw [(row _).tsum_eq,(col _).tsum_eq] at eq
  rw [tsum_mul_left,sh.tsum_eq] at eq
  constructor
  · have sr := ((summable_prod_of_nonneg (f:=fun p : ℕ×ℕ => M p.2 p.1)
        (fun p => nonneg (p.2,p.1))).1 joint.prod_symm).2
    simpa only [(row _).tsum_eq] using sr
  · rw [eq]
    have H : 4*(π^2/(8*a))=π/h := by dsimp only [a]; field_simp; ring
    linarith only [H,(total_loss ap).2]

end ModularTwelve
