import CuspFamily
import WitnessEndpoint

namespace ModularTwelve
open Real Set MeasureTheory Filter Finset
open scoped Topology ENNReal

/-- A canonical cosine frequency system with a period divisible by all integers through Q.
The inversion involution pairs numerators at a common denominator. -/
structure CuspLattice where
  L : ℕ
  Q : ℕ
  S : Finset ℕ
  q : ℕ → ℕ
  dual : ℕ → ℕ
  period_pos : 0<L
  period : ∀ j,0<j → j≤Q → j∣L
  frequencies : ∀ k∈S,0<k ∧ 2*k≤L
  denominators : ∀ k∈S,2≤q k ∧ q k≤Q
  pairing : ∀ k∈S,dual k∈S ∧ dual (dual k)=k ∧ q (dual k)=q k

def CuspFeasible (P : CuspLattice) (α Δ : ℝ) : Prop :=
  ∃ (f₀ : ℝ → ℝ) (f : ℕ → ℝ → ℝ), Continuous f₀ ∧ (∀ k∈P.S,Continuous (f k)) ∧
  IntegrableOn (principalMass α f₀) (Ioi 0) ∧
  (∀ t : ℝ,0≤t → radialHankel (4*π*α) f₀ (t:ℂ)= -(f₀ t:ℂ)) ∧
  (∀ k∈P.S,∀ t : ℝ,0≤t → radialHankel ((4*π*α)/(P.q k)) (f (P.dual k)) (t:ℂ)= -(f k t:ℂ)) ∧
  (∀ t : ℝ,0≤t → Δ≤2*α*(1+t^2) → ∀ j : ℕ,(j:ℝ)≤2*α*(1+t^2) →
    0≤spinPolynomial P.L P.S (f₀ t) (fun k => f k t) j) ∧
  0<signedCusp α 1 0 f₀+∑ k ∈ P.S,signedCusp α (P.q k) (2*π*k/P.L) (f (P.dual k))

noncomputable def cuspGap (P : CuspLattice) (c : ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {Δ : ℝ | 0<Δ ∧ CuspFeasible P ((c-1)/24) Δ})

noncomputable def cuspGapCoefficient :=
  max (4*(1+criticalSlit^2)/criticalSlit) (4*criticalSlit)*arithmeticRadiusCoefficient

private theorem q_bound (P : CuspLattice) {k : ℕ} (hk : k∈P.S) {A : ℝ} (hL : (P.L:ℝ)≤A) :
    2≤(P.q k:ℝ) ∧ (P.q k:ℝ)≤2*√A := by
  obtain ⟨q2,qmax⟩ := P.denominators k hk
  let n := P.q k-1
  have ns : P.q k=n+1 := by dsimp [n]; omega
  have nd := P.period n (by omega) (by omega)
  have qd := P.period (n+1) (by omega) (by omega)
  have co : Nat.Coprime n (n+1) := by simp
  have prod := Nat.le_of_dvd P.period_pos (co.mul_dvd_of_dvd_of_dvd nd qd)
  have b : (n:ℝ)*((n:ℝ)+1)≤(P.L:ℝ) := by exact_mod_cast prod
  have hp : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have ap : 0≤A := le_trans (by positivity : 0≤(P.L:ℝ)) hL
  have root := sq_sqrt ap
  refine ⟨by exact_mod_cast q2,?_⟩
  rw [ns,Nat.cast_add,Nat.cast_one]
  have bd : ((n:ℝ)+1)^2≤(2*√A)^2 := by nlinarith only [root,b,hL,mul_nonneg (sub_nonneg.mpr hp) (by positivity : 0≤(n:ℝ)+1)]
  exact le_of_sq_le_sq bd (by positivity)

private theorem radius_from_states {α Δ r : ℝ} (P : CuspLattice) (ha : 2≤α)
    (scale : exp 1≤4*π*α ∧ 4*exp 2≤4*π*α ∧
      (4*π*α)*exp (-((4*π*α)*criticalSlit/4))≤radialConstant/128 ∧
      cuspLogCoefficient*log (4*π*α)<√(4*π*α)*criticalSlit/4)
    (hL : (P.L:ℝ)≤Δ ∨ (P.L:ℝ)≤2*α) (test : CuspFeasible P α Δ)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit) (dr : Δ≤2*α*(1+r^2)) :
    criticalSlit-r≤arithmeticRadiusCoefficient*(log (4*π*α)/(4*π*α))^(2/3:ℝ) := by
  obtain ⟨f₀,f,fc,cc,mass,eig,cross,spin,vac⟩ := test
  have ap : 0<α := by linarith
  have rp := (half_pos critical_slit_value.1).le.trans hr
  have per : (P.L:ℝ)≤2*α*(1+r^2) := hL.elim (fun h => h.trans dr) (fun h => by nlinarith only [h,mul_nonneg ap.le (sq_nonneg r)])
  have tp := critical_slit_value.1
  have s := Real.self_le_sinh_iff.mpr (show 0≤π*criticalSlit/2 by positivity)
  rw [critical_slit_value.2] at s
  have r1 : r≤1 := by linarith only [s,mul_le_mul_of_nonneg_right Real.two_le_pi tp.le,hr1]
  have Lb : (P.L:ℝ)≤4*π*α := by
    nlinarith only [per,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp r1 2) ap.le,mul_le_mul_of_nonneg_right Real.two_le_pi ap.le,ap]
  have sub : P.S⊆Finset.range P.L := fun k hk => by
    obtain ⟨h,b⟩ := P.frequencies k hk
    exact Finset.mem_range.mpr (by omega)
  have card : P.S.card≤P.L := by simpa using Finset.card_le_card sub
  apply arithmetic_family_radius P.S P.q P.dual ha scale.1 scale.2.1 scale.2.2.1 scale.2.2.2 hr hr1
    P.period_pos (le_trans (by exact_mod_cast card) Lb) P.frequencies (fun _ hk => q_bound P hk Lb)
    P.pairing f₀ f fc cc mass eig cross _ vac
  intro t ht j hj
  have rt : r<t := ht
  have e : 2*α*(1+r^2)≤2*α*(1+t^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp rt.le 2) ap.le]
  exact spin t (rp.trans rt.le) (dr.trans e) j ((le_trans (by exact_mod_cast hj.le) per).trans e)


theorem cusp_feasible_gap_bound {α Δ : ℝ} (P : CuspLattice) (ha : 100≤α) (hΔ : 0<Δ)
    (scale : exp 1≤4*π*α ∧ 4*exp 2≤4*π*α ∧
      (4*π*α)*exp (-((4*π*α)*criticalSlit/4))≤radialConstant/128 ∧
      cuspLogCoefficient*log (4*π*α)<√(4*π*α)*criticalSlit/4)
    (hL : (P.L:ℝ)≤Δ ∨ (P.L:ℝ)≤2*α) (test : CuspFeasible P α Δ) :
    2*α*(1+criticalSlit^2)-cuspGapCoefficient*α*(log (4*π*α)/(4*π*α))^(2/3:ℝ) ≤ Δ := by
  let T := criticalSlit
  let A := 4*π*α
  let u := (log A/A)^(2/3:ℝ)
  let K := max (4*(1+T^2)/T) (4*T)
  have tp : 0<T := critical_slit_value.1
  have ap : 0<α := by linarith
  have hA : 1≤A := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right Real.two_le_pi ap.le,ha]
  have u0 : 0≤u := Real.rpow_nonneg (div_nonneg (log_nonneg hA) (zero_le_one.trans hA)) _
  have cp : 0≤arithmeticRadiusCoefficient := by
    unfold arithmeticRadiusCoefficient
    linarith only [le_max_left (1:ℝ) ((cuspLogCoefficient/(2*lossConstant))^(2/3:ℝ))]
  have k0 : 0≤K := (show 0≤4*T by positivity).trans (le_max_right _ _)
  have get (r : ℝ) (h : T/2≤r) (h1 : r<T) (hD : Δ≤2*α*(1+r^2)) :
      T-r≤arithmeticRadiusCoefficient*u := by
    exact radius_from_states P (by linarith) scale hL test h h1 hD
  change 2*α*(1+T^2)-K*arithmeticRadiusCoefficient*α*u ≤ Δ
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

/-- Quantitative lower bound on the actual infimum, uniformly for every lattice whose
period fits inside the unitarity window already at energy 2α. -/
theorem arithmetic_gap_lower : ∀ᶠ c : ℝ in atTop, ∀ P : CuspLattice,(P.L:ℝ)≤2*((c-1)/24) →
    ENNReal.ofReal ((c-1)/slopeConstant-cuspGapCoefficient*c^(1/3:ℝ)*(log c)^(2/3:ℝ))≤cuspGap P c := by
  have Ainf : Tendsto (fun c : ℝ => 4*π*((c-1)/24)) atTop atTop := by
    have inf := (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).atTop_mul_const (show 0<4*π/24 by positivity)
    apply inf.congr
    intro c
    dsimp; ring
  filter_upwards [Ainf.eventually cusp_large_scale,eventually_ge_atTop (2401:ℝ)] with c largeScale hc
  intro P hL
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
  have k0 : 0≤cuspGapCoefficient := by
    have t := critical_slit_value.1
    unfold cuspGapCoefficient arithmeticRadiusCoefficient
    exact mul_nonneg ((show 0≤4*criticalSlit by positivity).trans (le_max_right _ _))
      (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)))
  apply le_sInf
  rintro _ ⟨Δ,⟨hΔ,test⟩,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  have h := cusp_feasible_gap_bound P ha hΔ largeScale (Or.inr hL) test
  rw [leading]
  change 2*α*(1+criticalSlit^2)-cuspGapCoefficient*α*(log A/A)^(2/3:ℝ)≤Δ at h
  linarith only [h,mul_le_mul_of_nonneg_left scale k0]


private theorem cusp_energy_weight {α t : ℝ} (ha : 2≤α) (ht : 0≤t) :
    spinVacWeight α (2*α*t^2)=radialVacuum α t := by
  have ap : 0<α := by linarith
  have conv (j : ℝ) (hj : j≤2*α) : 4*π*√((2*α*t^2)*(2*α-j))=2*(4*π*α)*t*√(1-j/(2*α)) := by
    have s : 0≤1-j/(2*α) := by rw [sub_nonneg,div_le_one (by positivity)]; exact hj
    have eq : (2*α*t^2)*(2*α-j)=(2*α*t)^2*(1-j/(2*α)) := by field_simp
    rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]; ring
  unfold spinVacWeight radialVacuum
  rw [conv 1 (by linarith),conv 2 (by linarith)]
  have zero := conv 0 (by positivity)
  simp only [sub_zero,zero_div,Real.sqrt_one,mul_one] at zero
  rw [zero,show (2:ℝ)/(2*α)=1/α by field_simp]

private theorem cusp_hankel_energy {α : ℝ} (ha : 0<α) (g : ℝ → ℝ) {t : ℝ} (ht : 0≤t) :
    radialHankel (4*π*α) (fun s => g (2*α*s^2)) (t:ℂ)=(spinTransform g (2*α*t^2):ℂ) := by
  let A := 4*π*α
  let G (E : ℝ) := g E*spinJ (4*π*√(E*(2*α*t^2)))
  have eq (s : ℝ) (hs : 0≤s) : 4*π*√((2*α*s^2)*(2*α*t^2))=2*A*s*t := by
    rw [show (2*α*s^2)*(2*α*t^2)=(2*α*s*t)^2 by ring,Real.sqrt_sq (by positivity)]; dsimp [A]; ring
  have realJ (u : ℝ) : radialJ (u:ℂ)=(spinJ u:ℂ) := by
    unfold radialJ spinJ
    simp_rw [←Complex.ofReal_mul,←Complex.ofReal_cos]
    rw [intervalIntegral.integral_ofReal,Complex.ofReal_div]
  have e := setIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi
    (f:=fun s : ℝ => (g (2*α*s^2):ℂ)*radialJ (((2*A*s:ℝ):ℂ)*(t:ℂ))*(s:ℂ))
    (g:=fun s : ℝ => ((s*G (2*α*s^2):ℝ):ℂ)) (fun s hs => by
      dsimp only; rw [←Complex.ofReal_mul,realJ]; dsimp [G]; rw [eq _ (le_of_lt hs)]; push_cast; ring)
  have sub := spin_energy_substitution (show 0<2*α by positivity) G
  unfold radialHankel spinTransform
  rw [e,integral_complex_ofReal]
  have norm : 2*A*(∫ s in Ioi (0:ℝ),s*G (2*α*s^2))=2*π*(∫ E in Ioi (0:ℝ),G E) := by
    rw [←sub]; dsimp [A]; ring
  exact_mod_cast norm

/-- The same radial witness lies in every cusp family by setting the nonconstant
characters to zero. The integral identities fix the vacuum sign and the normalization. -/
theorem spinless_cusp_lift {α T : ℝ} (P : CuspLattice) (ha : 2≤α)
    (large : 4*exp 2≤4*π*α) {g : ℝ → ℝ} (w : SpinlessFeasible α T g) :
    CuspFeasible P α (2*α+T) := by
  let A := 4*π*α
  let f (t : ℝ) := g (2*α*t^2)
  let W (E : ℝ) := g E*spinVacWeight α E
  let V (t : ℝ) := f t*radialVacuum α t*t
  have ap : 0<α := by linarith
  have Ap : 0<A := by dsimp [A]; positivity
  have fc : Continuous f := w.continuous.comp_continuous (by fun_prop) (fun t => show 0≤2*α*t^2 by positivity)
  have sub := spin_energy_substitution (show 0<2*α by positivity) W
  have eq := setIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi
    (f:=fun t : ℝ => t*W (2*α*t^2)) (g:=V) fun t ht => by
      dsimp [W,V,f]; rw [cusp_energy_weight ha (le_of_lt ht)]; ring
  rw [eq] at sub
  have vac : 0< -(2*A)*(∫ t in Ioi (0:ℝ),V t) := by
    have v := w.vacuum
    change 0< -(2*π)*(∫ E in Ioi (0:ℝ),W E) at v
    rw [←sub] at v
    dsimp [A]; linarith only [v]
  have si : IntegrableOn V (Ioi 0) := by
    by_contra h
    rw [integral_undef h,mul_zero] at vac
    exact lt_irrefl _ vac
  have ni : IntegrableOn (fun t => ‖V t‖) (Ioi 0) volume := si.norm
  have mi : IntegrableOn (principalMass α f) (Ioi 0) := ni.congr_fun
    (fun t ht => by change ‖f t*radialVacuum α t*t‖=|f t| *radialVacuum α t*t
                    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (spin_vac_weight_nonneg ha (le_of_lt ht)),abs_of_nonneg (show 0≤t from le_of_lt ht)]) measurableSet_Ioi
  have eig (t : ℝ) (ht : 0≤t) : radialHankel A f (t:ℂ)= -(f t:ℂ) := by
    rw [cusp_hankel_energy ap g ht,w.fourier_minus _ (by positivity),Complex.ofReal_neg]
  have b := (principal_total_bessel_mass ha large fc mi (fun t ht => by rw [eig t ht,norm_neg,Complex.norm_real,Real.norm_eq_abs])).1
  refine ⟨f,fun _ _ => 0,fc,fun _ _ => continuous_const,mi,eig,?_,?_,?_⟩
  · intro k hk t ht
    simp [radialHankel]
  · intro t ht e j hj
    simp only [spinPolynomial,zero_mul,Finset.sum_const_zero,add_zero]
    exact w.band _ (by positivity) (by linarith only [e])
  · have zero (k : ℕ) : signedCusp α (P.q k) (2*π*k/P.L) (fun _ => 0)=0 := by
      simp [signedCusp,cuspVacuumEvaluation,radialHankel]
    rw [Finset.sum_eq_zero (fun k _ => zero k),add_zero]
    unfold signedCusp
    rw [div_one,principal_vacuum_moment ha fc b,←neg_mul]
    exact vac


private theorem cusp_lower_slope_limit :
    Tendsto (fun c : ℝ => ((c-1)/slopeConstant-cuspGapCoefficient*c^(1/3:ℝ)*(log c)^(2/3:ℝ))/c)
      atTop (𝓝 (1/slopeConstant)) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have a : Tendsto (fun c : ℝ => (log c/c)^(2/3:ℝ)) atTop (𝓝 0) := by
    simpa only [id_eq,Real.zero_rpow (by norm_num : (2/3:ℝ)≠0)] using h.rpow_const (Or.inr (by norm_num : (0:ℝ)≤2/3))
  have b : Tendsto (fun c : ℝ => (1-c⁻¹)/slopeConstant-cuspGapCoefficient*(log c/c)^(2/3:ℝ)) atTop (𝓝 (1/slopeConstant)) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_inv_atTop_zero).div_const slopeConstant).sub (a.const_mul cuspGapCoefficient)
  apply b.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with c hc
  have cp : 0<c := zero_lt_one.trans hc
  have eq : c^(1/3:ℝ)*c^(2/3:ℝ)=c := by rw [←Real.rpow_add cp]; norm_num
  have nn : c^(2/3:ℝ)≠0 := (Real.rpow_pos_of_pos cp _).ne'
  have sp : slopeConstant≠0 := by unfold slopeConstant; positivity
  rw [Real.div_rpow (log_nonneg hc.le) cp.le]
  field_simp [cp.ne',nn,sp]
  linear_combination (norm:=ring_nf) cuspGapCoefficient*(log c)^(2/3:ℝ)*slopeConstant*eq

/-- For any fixed or growing system whose period eventually fits below 2α, the
projected estimates give exactly the same optimized slope on all rational cusps. -/
theorem arithmetic_slope_of_projected_estimates (bounds : ProjectedEstimates) (P : ℝ → CuspLattice)
    (period : ∀ᶠ c : ℝ in atTop,((P c).L:ℝ)≤2*((c-1)/24)) :
    Tendsto (fun c : ℝ => c/(cuspGap (P c) c).toReal) atTop (𝓝 slopeConstant) := by
  have lp : 0<slopeConstant := by unfold slopeConstant; positivity
  have shifts : Tendsto (fun c : ℝ => c-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have Ainf : Tendsto (fun c : ℝ => 4*π*((c-1)/24)) atTop atTop := by
    apply ((tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).atTop_mul_const (show 0<4*π/24 by positivity)).congr
    intro c; dsimp; ring
  have bound (ε : ℝ) (he : 0<ε) : ∀ᶠ c : ℝ in atTop,
      cuspGap (P c) c≠⊤ ∧ (cuspGap (P c) c).toReal/c≤1/slopeConstant+ε := by
    have lim := prescribed_band_limit.eventually_lt_const (show 1/slopeConstant<1/slopeConstant+ε by linarith)
    filter_upwards [lim,shifts.eventually bounds,Ainf.eventually cusp_large_scale,eventually_ge_atTop (49:ℝ)] with c u est scales hc
    let d := c-1
    let α := d/24
    have hd : 39≤d := by dsimp [d]; linarith
    have ha : 2≤α := by dsimp [α,d]; linarith
    obtain ⟨tail,band,vac⟩ := est
    have w : SpinlessFeasible α (seedThreshold d) (projectedSeed d) :=
      ⟨projected_seed_continuous hd,tail,fun _ hE => projected_seed_fourier_minus hd tail hE,vac,fun E _ hE => band E hE⟩
    have rule := spinless_cusp_lift (P c) ha scales.2.1 w
    have dp : 0<2*α+seedThreshold d := by unfold seedThreshold; nlinarith only [ha,mul_nonneg (by linarith : 0≤d) (sq_nonneg (spinSite d 0))]
    have ub : cuspGap (P c) c≤ENNReal.ofReal (2*α+seedThreshold d) := sInf_le ⟨_,⟨dp,rule⟩,rfl⟩
    have finite := (ub.trans_lt ENNReal.ofReal_lt_top).ne
    have b := (ENNReal.le_ofReal_iff_toReal_le finite dp.le).1 ub
    refine ⟨finite, (div_le_div_of_nonneg_right b (by linarith : (0:ℝ)≤c)).trans ?_⟩
    change ((c-1)/12+seedThreshold (c-1))/c<_ at u
    change (2*((c-1)/24)+seedThreshold (c-1))/c≤_
    rw [show 2*((c-1)/24)=(c-1)/12 by ring]
    exact u.le
  have ratio : Tendsto (fun c : ℝ => (cuspGap (P c) c).toReal/c) atTop (𝓝 (1/slopeConstant)) := by
    apply tendsto_order.2
    constructor
    · intro x hx
      filter_upwards [cusp_lower_slope_limit.eventually_const_lt hx,bound 1 zero_lt_one,arithmetic_gap_lower,period] with c h b lower per
      have M := ENNReal.toReal_mono b.1 (lower (P c) per)
      have low (v : ℝ) : v≤(ENNReal.ofReal v).toReal := by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
      exact h.trans_le (div_le_div_of_nonneg_right ((low _).trans M) (by linarith only [per,(show (0:ℝ)≤((P c).L:ℝ) by positivity)]))
    · intro x hx
      filter_upwards [bound ((x-1/slopeConstant)/2) (by linarith)] with c h
      exact h.2.trans_lt (by linarith)
  simpa only [inv_div,one_div,inv_inv] using ratio.inv₀ (by positivity)


end ModularTwelve
