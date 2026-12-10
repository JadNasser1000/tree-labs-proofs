import AdmissibleRadius

namespace ModularTwelve
open Real Set MeasureTheory
open scoped ENNReal

noncomputable def gapCoefficient : ℝ :=
  max (4*(1+criticalSlit^2)/criticalSlit) (4*criticalSlit) * radiusCoefficient

def rulesOut (α Δ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ p, Δ ≤ 2*α*(1+(p.1^2+p.2^2)/2) → 0≤f p

noncomputable def continuousSpinGap (c : ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {Δ : ℝ | 0<Δ ∧ ∃ f,Admissible ((c-1)/24) f ∧ rulesOut ((c-1)/24) Δ f})

noncomputable def slopeConstant : ℝ := 12*π^2/(π^2+4*(log (1+√2))^2)

theorem feasible_gap_bound {α Δ : ℝ} (ha : 100≤α) (hΔ : 0<Δ) {f : ℝ × ℝ → ℝ}
    (had : Admissible α f) (hE : rulesOut α Δ f) :
    2*α*(1+criticalSlit^2)-gapCoefficient*α*(log (4*π*α)/(4*π*α))^(2/3:ℝ) ≤ Δ := by
  let T := criticalSlit
  let A := 4*π*α
  let u := (log A/A)^(2/3:ℝ)
  let K := max (4*(1+T^2)/T) (4*T)
  have tp : 0<T := critical_slit_value.1
  have ap : 0<α := by linarith
  have hA : 1≤A := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right Real.two_le_pi ap.le,ha]
  have u0 : 0≤u := Real.rpow_nonneg (div_nonneg (log_nonneg hA) (zero_le_one.trans hA)) _
  have cp : 0≤radiusCoefficient := by
    unfold radiusCoefficient
    linarith only [le_max_left (1:ℝ) (((log 3600+log 6145+7)/(2*lossConstant))^(2/3:ℝ))]
  have k0 : 0≤K := (show 0≤4*T by positivity).trans (le_max_right _ _)
  have get (r : ℝ) (h : T/2≤r) (h1 : r<T) (hD : Δ≤2*α*(1+r^2)) :
      T-r≤radiusCoefficient*u := by
    apply admissible_radius ha h h1 had
    intro p hp
    exact hE p (hD.trans (mul_le_mul_of_nonneg_left (by change ¬(_≤_) at hp; linarith only [lt_of_not_ge hp]) (by positivity)))
  change 2*α*(1+T^2)-K*radiusCoefficient*α*u ≤ Δ
  by_cases lo : Δ≤2*α*(1+(T/2)^2)
  · have H := get (T/2) le_rfl (by linarith) lo
    have hL : 4*(1+T^2)/T≤K := le_max_left _ _
    have C : 4*(1+T^2)≤K*T := (div_le_iff₀ tp).1 hL
    have B := mul_le_mul_of_nonneg_left H k0
    nlinarith only [mul_le_mul_of_nonneg_right C ap.le,mul_le_mul_of_nonneg_right B ap.le,hΔ]
  · by_cases high : 2*α*(1+T^2)≤Δ
    · exact (sub_le_self _ (by positivity)).trans high
    let r := √(Δ/(2*α)-1)
    have aux : (T/2)^2<Δ/(2*α)-1 := by
      have h := (lt_div_iff₀ (show 0<2*α by positivity)).2 (show (1+(T/2)^2)*(2*α)<Δ by linarith only [lt_of_not_ge lo,mul_comm (2*α) (1+(T/2)^2)])
      linarith
    have rs : r^2=Δ/(2*α)-1 := Real.sq_sqrt (le_trans (sq_nonneg _) aux.le)
    have v : Δ=2*α*(1+r^2) := by rw [rs]; field_simp; ring
    have hr : T/2≤r := by dsimp [r]; exact Real.le_sqrt_of_sq_le aux.le
    have h1 : r<T := by
      by_contra! H
      have L := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le H 2) (show 0≤2*α by positivity)
      nlinarith only [L,v,lt_of_not_ge high]
    have loss := get r hr h1 v.le
    have diff : T^2-r^2 ≤ 2*T*(T-r) := by nlinarith only [sq_nonneg (T-r)]
    have B := mul_le_mul_of_nonneg_left loss (show 0≤4*T by positivity)
    have C := mul_le_mul_of_nonneg_right (show 4*T≤K from le_max_right _ _) (mul_nonneg cp u0)
    nlinarith only [mul_le_mul_of_nonneg_left diff ap.le,mul_le_mul_of_nonneg_left B ap.le,
      mul_le_mul_of_nonneg_left C ap.le,v]

theorem continuous_spin_gap_lower {c : ℝ} (hc : 2401≤c) :
    ENNReal.ofReal ((c-1)/slopeConstant-gapCoefficient*c^(1/3:ℝ)*(log c)^(2/3:ℝ)) ≤ continuousSpinGap c := by
  let α := (c-1)/24
  let A := 4*π*α
  have ha : 100≤α := by dsimp [α]; linarith
  have cp : 0<c := by linarith
  have ap : 0<α := by linarith
  have ac : α≤c := by dsimp [α]; linarith
  have aA : α≤A := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right Real.two_le_pi ap.le,ap]
  have Ac : A≤c := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right Real.pi_le_four ap.le,show 24*α=c-1 by dsimp [α]; ring,ap]
  have logA : 0≤log A := Real.log_nonneg (by linarith)
  have lc : 0≤log c := Real.log_nonneg (by linarith)
  have scale : α*(log A/A)^(2/3:ℝ) ≤ c^(1/3:ℝ)*(log c)^(2/3:ℝ) := by
    rw [Real.div_rpow logA (ap.le.trans aA)]
    have pp := Real.rpow_pos_of_pos (ap.trans_le aA) (2/3:ℝ)
    have a2 := Real.rpow_le_rpow ap.le aA (by norm_num : (0:ℝ)≤2/3)
    have l2 := Real.rpow_le_rpow logA (Real.log_le_log (ap.trans_le aA) Ac) (by norm_num : (0:ℝ)≤2/3)
    have a3 := Real.rpow_le_rpow ap.le ac (by norm_num : (0:ℝ)≤1/3)
    have split : α=α^(1/3:ℝ)*α^(2/3:ℝ) := by rw [←Real.rpow_add ap]; norm_num
    rw [mul_div_assoc',div_le_iff₀ pp]
    calc
      α*log A^(2/3:ℝ) = (α^(1/3:ℝ)*log A^(2/3:ℝ))*α^(2/3:ℝ) := by nth_rw 1 [split]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul a3 l2 (by positivity) (by positivity)) a2 (by positivity) (by positivity)
  have leading : (c-1)/slopeConstant=2*α*(1+criticalSlit^2) := by
    unfold slopeConstant criticalSlit
    dsimp [α]
    field_simp [Real.pi_pos.ne',show π^2+4*(log (1+√2))^2≠0 by positivity]
    ring
  have k0 : 0≤gapCoefficient := by
    have t := critical_slit_value.1
    unfold gapCoefficient radiusCoefficient
    exact mul_nonneg ((show 0≤4*criticalSlit by positivity).trans (le_max_right _ _))
      (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)))
  apply le_sInf
  rintro _ ⟨Δ,⟨hΔ,f,had,rule⟩,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  have h := feasible_gap_bound ha hΔ had rule
  rw [leading]
  change 2*α*(1+criticalSlit^2)-gapCoefficient*α*(log A/A)^(2/3:ℝ)≤Δ at h
  linarith only [h,mul_le_mul_of_nonneg_left scale k0]

/-- The original quantitative continuous-spin assertion, with both constants existentially
quantified and without an attainment hypothesis. -/
theorem continuous_spin_lower_theorem :
    ∃ c₀ C : ℝ, 49≤c₀ ∧ 0<C ∧ ∀ c : ℝ,c₀≤c →
      ENNReal.ofReal ((c-1)/slopeConstant-C*c^(1/3:ℝ)*(log c)^(2/3:ℝ))≤continuousSpinGap c := by
  refine ⟨2401,gapCoefficient,by norm_num,?_,fun _ hc => continuous_spin_gap_lower hc⟩
  have tp := critical_slit_value.1
  unfold gapCoefficient radiusCoefficient
  exact mul_pos ((show 0<4*criticalSlit by positivity).trans_le (le_max_right _ _))
    (mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _)))

end ModularTwelve
