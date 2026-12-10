import LocalFactor

namespace ModularTwelve
open Real Set Filter Finset
open scoped Topology

private theorem product_on_indices {d : ℝ} (hd : 39≤d) (x : ℝ) (S : Finset ℕ) :
    (∏' n,detunedPair d x n)≤∏ n∈S,detunedPair d x n := by
  apply le_of_tendsto (detuned_product hd x).1.hasProd
  filter_upwards [eventually_ge_atTop S] with T hST
  have hp := Finset.prod_sdiff hST (f:=detunedPair d x)
  rw [←hp]
  apply mul_le_of_le_one_left (Finset.prod_nonneg (fun n _ => (detuned_pair_bounds hd x n).1.le))
  exact Finset.prod_le_one₀ (fun n _ => (detuned_pair_bounds hd x n).1.le) (fun n _ => (detuned_pair_bounds hd x n).2.1)

/-- A whole translated window of actual product factors enforces an exponential rate.
The exponent is the limiting site density times the width times minus the log of the
window bound. The conclusion is for the complete infinite product. -/
theorem single_window_attenuation {d a b M ρ k : ℝ} (hd : 39≤d) (ab : a≤b) (rp : 0<ρ) (gap : M<ρ)
    (upper : ∀ u∈Icc a b,((1-exp (π*u))/(1+exp (π*u)))^2≤M)
    (rate : k< -(2*d/3)*(b-a)*log ρ) :
    ∀ᶠ x : ℝ in atTop,(∏' n,detunedPair d x n)≤exp (-k*x) := by
  have dp : 0<d := by linarith
  have lim := (translated_count_limit dp ab).mul_const (log ρ)
  have lt := lim.eventually_lt_const (show (2*d/3)*(b-a)*log ρ< -k by linarith only [rate])
  have uniform := real_window_factor_bound dp (sub_pos.mpr gap) upper
  filter_upwards [lt,uniform,eventually_ge_atTop (spinSite d 0-a),eventually_gt_atTop (0:ℝ)] with x ex bound large xp
  let Na := siteCountBelow d (x+a)
  let Nb := siteCountBelow d (x+b)
  let S := Finset.Ico (Na-1) (Nb-1)
  have left : spinSite d 0≤x+a := by linarith only [large]
  have edge := (spin_site_spec dp 0).1.le.trans left
  have xb := add_le_add_right ab x
  have ia := site_index_below dp edge
  have ib := site_index_below dp (edge.trans xb)
  have A : 0<Na := (ia 0).2 left
  have AB : Na≤Nb := by
    by_contra! lt
    have y := (ib Nb).2 (((ia Nb).1 lt).trans xb)
    exact (lt_irrefl Nb) y
  have card : (S.card:ℝ)=(Nb:ℝ)-(Na:ℝ) := by
    have h : S.card=Nb-Na := by dsimp only [S]; rw [Nat.card_Ico]; omega
    rw [h,Nat.cast_sub AB]
  have step (n : ℕ) (hn : n∈S) : detunedPair d x n≤ρ := by
    have ix := Finset.mem_Ico.mp hn
    have low : ¬n+1<Na := by omega
    have high : n+1<Nb := by omega
    have L := lt_of_not_ge (fun h => low ((ia _).2 h))
    have R := (ib _).1 high
    have B := bound n (show spinSite d (n+1)-x∈Icc a b by constructor <;> linarith only [L,R])
    linarith only [B]
  calc
    (∏' n,detunedPair d x n)≤∏ n∈S,detunedPair d x n := product_on_indices hd x S
    _≤∏ _n∈S,ρ := Finset.prod_le_prod₀ (fun n _ => (detuned_pair_bounds hd x n).1.le) step
    _=exp ((S.card:ℝ)*log ρ) := by rw [Finset.prod_const,Real.exp_nat_mul,exp_log rp]
    _≤exp (-k*x) := by
      apply exp_le_exp.mpr
      rw [card]
      change (((Nb:ℝ)-(Na:ℝ))/x)*log ρ< -k at ex
      rw [div_mul_eq_mul_div] at ex
      exact ((div_lt_iff₀ xp).mp ex).le

end ModularTwelve

