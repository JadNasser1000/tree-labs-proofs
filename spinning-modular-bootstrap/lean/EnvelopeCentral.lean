import EnvelopeMesh
import EnvelopeProfile

namespace ModularTwelve
open Real Set

noncomputable def centralNumerator : ℝ := 8*π^2*cosh (2*π)^2+π^2/2
noncomputable def centralDenominator : ℝ := (π/(2*(exp (π/2)+1)))^2
noncomputable def centralLoss : ℝ := log (centralNumerator/centralDenominator)

private theorem central_upper {s δ h : ℝ} (hp : 0<h) (h1 : h≤1) (hs : |s|≤4*h)
    (hd : |δ|≤h) (hc : 0≤cos (π*δ)) :
    translatedFactor s δ ≤ centralNumerator*h^2 := by
  let t := π*s/2
  have atv : |t|=π*|s|/2 := by dsimp [t]; rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have R : |t|≤2*π*h := by rw [atv]; nlinarith only [mul_le_mul_of_nonneg_left hs pi_pos.le]
  have B : |t|≤2*π := R.trans (mul_le_of_le_one_right (by positivity) h1)
  have U := sinh_le_mul_cosh (abs_nonneg t)
  rw [←abs_sinh] at U
  have V := mul_le_mul R (cosh_strictMonoOn.monotoneOn (abs_nonneg t) (by positivity : 0≤2*π) B)
    (cosh_pos _).le (by positivity : 0≤2*π*h)
  have P := pow_le_pow_left₀ (abs_nonneg _) (U.trans V) 2
  rw [sq_abs] at P
  have A : cosh (π*s)-1=2*sinh t^2 := by
    rw [show π*s=2*t by dsimp [t]; ring,cosh_two_mul]; linarith only [cosh_sq_sub_sinh_sq t]
  have Q := one_sub_cos_quad (π*δ)
  have D := pow_le_pow_left₀ (abs_nonneg δ) hd 2
  rw [sq_abs] at D
  unfold translatedFactor
  apply (div_le_self (sub_nonneg.mpr ((cos_le_one _).trans (one_le_cosh _)))
    (show 1≤cosh (π*s)+cos (π*δ) by linarith only [one_le_cosh (π*s),hc])).trans
  dsimp only [centralNumerator]
  nlinarith only [A,P,Q,mul_le_mul_of_nonneg_left D (sq_nonneg π)]

private theorem central_lower {h : ℝ} (hp : 0<h) (h1 : h≤1) :
    centralDenominator*h^2≤limitingSitePair (h/2) := by
  let t := π*(h/2)
  let Z := exp t
  have tp : 0<t := by dsimp only [t]; positivity
  have zp : 0<Z := exp_pos _
  have zu : Z≤exp (π/2) := exp_le_exp.mpr (by dsimp [t]; nlinarith only [mul_le_mul_of_nonneg_left h1 pi_pos.le])
  have L : t≤Z-1 := by linarith only [add_one_le_exp t]
  have A := div_le_div_of_nonneg_left tp.le (show 0<Z+1 by positivity) (show Z+1≤exp (π/2)+1 by linarith only [zu])
  have B := div_le_div_of_nonneg_right L (show 0≤Z+1 by positivity)
  have P := pow_le_pow_left₀ (by positivity : 0≤t/(exp (π/2)+1)) (A.trans B) 2
  unfold limitingSitePair; rw [abs_of_pos (half_pos hp),neg_mul,exp_neg]
  change centralDenominator*h^2≤((1-Z⁻¹)/(1+Z⁻¹))^2
  rw [show (1-Z⁻¹)/(1+Z⁻¹)=(Z-1)/(Z+1) by field_simp]
  convert P using 1
  dsimp only [centralDenominator,t]; field_simp

namespace EnvelopeMesh
theorem central_index (M : EnvelopeMesh) (i : ℤ) (small : |M.offset i|≤M.mesh) :
    bandProfile (M.mesh/2)≤M.mass i+centralLoss := by
  have near : |M.offset i|≤M.x/8 := by linarith only [small,M.mesh_le_one,M.large]
  lift i to ℕ using M.near_index near with n
  have g := M.near_geometry n near
  let y := spinSite M.d (n+1)
  let δ := (spinSite M.d (n+2)-y)/4
  have D : |δ|≤M.mesh := by rw [abs_of_pos g.2.2.2.1]; exact g.2.2.2.2.1
  have S : |M.x-y|≤4*M.mesh := by rw [abs_sub_comm]; linarith only [g.1,small]
  have P := site_pair_le_translated M.x y δ g.2.2.2.2.2
  have U := central_upper M.mesh_pos M.mesh_le_one S D g.2.2.2.2.2
  change detunedPair M.d M.x n ≤ _ at P
  have L := central_lower M.mesh_pos M.mesh_le_one
  have cp : 0<centralDenominator := by unfold centralDenominator; positivity
  have ap : 0<centralNumerator := by unfold centralNumerator; positivity
  have K := mul_le_mul_of_nonneg_left L (div_pos ap cp).le
  have eq : centralNumerator/centralDenominator*(centralDenominator*M.mesh^2)=centralNumerator*M.mesh^2 := by field_simp
  rw [eq] at K
  have pos := (detuned_pair_bounds M.charge M.x n).1
  have Lp : 0<limitingSitePair (M.mesh/2) := (mul_pos cp (sq_pos_of_pos M.mesh_pos)).trans_le L
  have logK := log_le_log pos (P.trans (U.trans K))
  rw [log_mul (div_pos ap cp).ne' Lp.ne'] at logK
  rw [profile_log_pair (half_pos M.mesh_pos)]
  change _≤ -log (detunedPair M.d M.x n)+log (centralNumerator/centralDenominator)
  linarith only [logK]

end EnvelopeMesh
end ModularTwelve
