import CuspVacuumMoment
import Residues

namespace ModularTwelve
open MeasureTheory Real Set Finset Filter
open scoped Topology

/-- The signed, vacuum-descendant evaluation on a component obtained by negative Hankel crossing. -/
noncomputable def signedCusp (α q θ : ℝ) (h : ℝ → ℝ) :=
  -(cuspVacuumEvaluation α θ (radialHankel ((4*π*α)/q) h)).re

private theorem principal_budget {α r : ℝ} (ha : 2≤α) (hr : 0≤r) {f : ℝ → ℝ}
    (fc : Continuous f) (mass : IntegrableOn (principalMass α f) (Ioi 0))
    (bi : IntegrableOn (besselMass (4*π*α) f) (Ioi 0)) (fp : ∀ t∈Ioi r,0≤f t) :
    let D := ∫ t in (0:ℝ)..r,principalMass α f t
    let E := ∫ t in Ioi r,principalMass α f t
    0≤D ∧ 0≤E ∧ signedCusp α 1 0 f≤2*(4*π*α)*(D-E) := by
  let S (t : ℝ) := f t*radialVacuum α t*t
  have vc : Continuous (radialVacuum α) := by have := continuous_radial_i; unfold radialVacuum; fun_prop
  have sc : Continuous S := (fc.mul vc).mul continuous_id
  have pc : Continuous (principalMass α f) := (fc.abs.mul vc).mul continuous_id
  have absS (t : ℝ) (ht : 0≤t) : |S t|=principalMass α f t := by
    simp [S,principalMass,abs_mul,abs_of_nonneg (spin_vac_weight_nonneg ha ht),abs_of_nonneg ht]
  have si : IntegrableOn S (Ioi 0) := mass.mono' sc.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (absS t (le_of_lt ht)).le)
  have ext : (∫ t in Ioi r,S t)=∫ t in Ioi r,principalMass α f t :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp [S,principalMass,abs_of_nonneg (fp t ht)])
  have split := intervalIntegral.integral_interval_add_Ioi si (si.mono_set (Ioi_subset_Ioi hr))
  rw [ext] at split
  have inner := intervalIntegral.integral_mono_on (μ:=volume) hr
    (sc.neg.intervalIntegrable _ _) (pc.intervalIntegrable _ _)
    (fun t ht => (neg_le_abs (S t)).trans_eq (absS t ht.1))
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at inner
  refine ⟨intervalIntegral.integral_nonneg hr (fun t ht => (absS t ht.1).symm ▸ abs_nonneg _),
    setIntegral_nonneg measurableSet_Ioi (fun t ht => (absS t (hr.trans (le_of_lt ht))).symm ▸ abs_nonneg _),?_⟩
  unfold signedCusp
  rw [div_one,principal_vacuum_moment ha fc bi]
  have ap : 0<α := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_right inner _) (show 0≤2*(4*π*α) by positivity))
  dsimp only [S] at split ⊢
  linarith only [congrArg (fun x : ℝ => (2*(4*π*α))*x) split]

private theorem pair_integrable {α q r : ℝ} (ha : 2≤α) (hq : 2≤q) (hr : criticalSlit/2≤r)
    {f g : ℝ → ℝ} (gc : Continuous g) (fp : ∀ t∈Ioi r,0≤f t)
    (dom : ∀ t∈Ioi r,|g t|≤2*f t) (em : IntegrableOn (principalMass α f) (Ioi r)) :
    IntegrableOn (besselMass ((4*π*α)/q) g) (Ioi 0) := by
  have R := (half_pos critical_slit_value.1).le.trans hr
  have int := em.congr_fun (g:=fun t => f t*radialVacuum α t*t)
    (fun t ht => by simp [principalMass,abs_of_nonneg (fp t ht)]) measurableSet_Ioi
  have ext := (cusp_exterior_mass ha hq hr gc.measurable dom int).1
  have cont : Continuous (besselMass ((4*π*α)/q) g) :=
    (gc.abs.mul (continuous_radial_i.comp (by fun_prop))).mul continuous_id
  rw [←Ioc_union_Ioi_eq_Ioi R,integrableOn_union]
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le R).mp (cont.intervalIntegrable _ _),ext⟩

private theorem large_component {S : Finset ℕ} {A D E v₀ : ℝ} {v : ℕ → ℝ}
    (hA : 0<A) (card : (S.card:ℝ)≤A) (_de : 0≤D) (ee : 0≤E)
    (budget : v₀≤2*A*(D-E)) (pos : 0<v₀+∑ k ∈ S,v k) :
    (0<D ∧ E≤2*D) ∨ ∃ k∈S,0<v k ∧ E≤2*v k := by
  by_cases good : 0<D ∧ E≤2*D
  · exact Or.inl good
  right
  have flip : 2*D≤E := by by_contra! l; exact good ⟨by linarith,l.le⟩
  have z : v₀≤ -(A*E) := by nlinarith only [budget,mul_le_mul_of_nonneg_left flip hA.le]
  by_contra! no
  have all (k : ℕ) (hk : k∈S) : v k≤E := by
    by_contra! lt
    linarith only [no k hk (ee.trans_lt lt),lt,ee]
  have sum := Finset.sum_le_sum all
  simp only [sum_const,nsmul_eq_mul] at sum
  linarith only [pos,z,sum,mul_le_mul_of_nonneg_right card ee]

/-- Uniform tested-radius bound on integer-spin cusp families with genuine paired crossing
and signed vacuum. Frequency and pairing data may be any canonical subset of one period. -/
theorem arithmetic_family_radius {α r : ℝ} {L : ℕ} (S : Finset ℕ) (q d : ℕ → ℕ)
    (ha : 2≤α) (hA : exp 1≤4*π*α) (large : 4*exp 2≤4*π*α)
    (small : (4*π*α)*exp (-((4*π*α)*criticalSlit/4))≤radialConstant/128)
    (growth : cuspLogCoefficient*log (4*π*α)<√(4*π*α)*criticalSlit/4)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit)
    (hL : 0<L) (card : (S.card:ℝ)≤4*π*α)
    (freq : ∀ k∈S,0<k ∧ 2*k≤L)
    (den : ∀ k∈S,2≤(q k:ℝ) ∧ (q k:ℝ)≤2*√(4*π*α))
    (dual : ∀ k∈S,d k∈S ∧ d (d k)=k ∧ q (d k)=q k)
    (f₀ : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (fc : Continuous f₀) (cc : ∀ k∈S,Continuous (f k))
    (mass : IntegrableOn (principalMass α f₀) (Ioi 0))
    (eig : ∀ t : ℝ,0≤t → radialHankel (4*π*α) f₀ (t:ℂ)= -(f₀ t:ℂ))
    (crossing : ∀ k∈S,∀ t : ℝ,0≤t → radialHankel ((4*π*α)/(q k)) (f (d k)) (t:ℂ)= -(f k t:ℂ))
    (spin : ∀ t∈Ioi r,∀ j<L,0≤spinPolynomial L S (f₀ t) (fun k => f k t) j)
    (vac : 0<signedCusp α 1 0 f₀+∑ k ∈ S,signedCusp α (q k) (2*π*k/L) (f (d k))) :
    criticalSlit-r≤arithmeticRadiusCoefficient*(log (4*π*α)/(4*π*α))^(2/3:ℝ) := by
  let A := 4*π*α
  let E := ∫ t in Ioi r,principalMass α f₀ t
  let v (k : ℕ) := signedCusp α (q k) (2*π*k/L) (f (d k))
  have rp := (half_pos critical_slit_value.1).le.trans hr
  have ap : 0<α := by linarith
  have Ap : 0<A := by dsimp [A]; positivity
  have dom (t : ℝ) (ht : t∈Ioi r) := integer_spin_domination hL S (f₀ t) (fun k => f k t) freq (spin t ht)
  have fp (t : ℝ) (ht : t∈Ioi r) := (dom t ht).1
  have bi := (principal_total_bessel_mass ha large fc mass (fun t ht => by rw [eig t ht,norm_neg,Complex.norm_real,Real.norm_eq_abs])).1
  obtain ⟨de,ee,budget⟩ := principal_budget ha rp fc mass bi fp
  apply cusp_radius_dichotomy hA growth hr hr1
  rcases large_component Ap card de ee budget vac with ⟨jp,ratio⟩|⟨k,hk,vp,pick⟩
  · exact Or.inl (principal_character_barrier ha large hr hr1 fc mass eig jp ratio)
  right
  let a := A/(q k)
  let M (i : ℕ) := ∫ t in Ioi (0:ℝ),besselMass a (f i) t
  obtain ⟨hdual,invol,qd⟩ := dual k hk
  obtain ⟨hq,qs⟩ := den k hk
  have aP : 0<a := div_pos Ap (by linarith)
  have mi := mass.mono_set (Ioi_subset_Ioi rp)
  have bound (i : ℕ) (hi : i∈S) := pair_integrable ha hq hr (cc i hi) fp
    (fun t ht => (dom t ht).2 i hi) mi
  have aI := bound (d k) hdual
  have norm := cusp_vacuum_norm (θ:=2*π*k/L) ha (radial_hankel_strip aP.le (cc (d k) hdual).measurable aI).2.2
  have base : v k≤8*a*M (d k) := by
    have realBound := neg_le_abs (cuspVacuumEvaluation α (2*π*k/L) (radialHankel a (f (d k)))).re
    apply (realBound.trans (Complex.abs_re_le_norm _)).trans (norm.trans_eq (by dsimp [M]; ring))
  have neq (i : ℕ) (hi : i∈S) (t : ℝ) (ht : 0≤t) := congrArg (fun z : ℂ => ‖z‖) (crossing i hi t ht)
  have massPos : 0<8*a*M (d k) := vp.trans_le base
  refine ⟨q k,hq,qs,?_⟩
  rcases le_total (M (d k)) (M k) with le|le
  · exact nonprincipal_character_barrier ha hq hr hr1 small (cc k hk) (cc (d k) hdual) aI le mi fp
      (fun t ht => (dom t ht).2 k hk) (fun t ht => by simpa using neq k hk t ht) vp pick
      (fun _ => by nlinarith only [base,massPos,mul_le_mul_of_nonneg_left le aP.le])
  · exact nonprincipal_character_barrier ha hq hr hr1 small (cc (d k) hdual) (cc k hk) (bound k hk) le mi fp
      (fun t ht => (dom t ht).2 (d k) hdual) (fun t ht => by simpa [invol,qd] using neq (d k) hdual t ht) vp pick
      (fun _ => by linarith only [base,massPos])
end ModularTwelve

