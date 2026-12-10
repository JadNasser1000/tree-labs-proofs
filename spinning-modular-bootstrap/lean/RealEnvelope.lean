import EnvelopeSum
import WitnessEndpoint

namespace ModularTwelve
open Real Set

/-- The actual infinite product satisfies the critical exponent without an
epsilon in the slope. The multiplicative constant may depend on charge. -/
theorem detuned_product_critical_envelope {d : ℝ} (hd : 39≤d) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 0≤x →
      (∏' n,detunedPair d x n) ≤ C*exp (-(2*π*d/3)*x) := by
  let k := 2*d/3
  let R := max 8 (8*spinEdge)
  let K := 8+2*centralLoss+2*(outerConstant*k+16)
  let B := max K (π*k*R)
  have dp : 0<d := by linarith only [hd]
  have kp : 0<k := by dsimp [k]; positivity
  refine ⟨exp B,exp_pos _,?_⟩
  intro x _
  have pos := (detuned_product hd x).2
  rw [←exp_log pos,←exp_add,exp_le_exp]
  have rate : 2*π*d/3=π*k := by dsimp [k]; ring
  rw [rate]
  by_cases large : R≤x
  · let M : EnvelopeMesh := ⟨d,x,hd,(le_max_left _ _).trans large,(le_max_right _ _).trans large⟩
    have H := M.mesh_log_bound
    have eq : π/M.mesh=π*k*x := by
      change π/(1/(k*x))=π*k*x
      rw [one_div,div_inv_eq_mul,mul_assoc]
    rw [eq] at H
    change π*k*x-8 ≤ -log (∏' n,detunedPair d x n)+2*centralLoss+2*(outerConstant*k+16) at H
    have BK : K≤B := le_max_left _ _
    dsimp only [K] at BK
    linarith only [H,BK]
  · have nn : 0≤∑' n,-log (detunedPair d x n) :=
      tsum_nonneg (fun n => neg_nonneg.mpr (log_nonpos (detuned_pair_bounds hd x n).1.le
        (detuned_pair_bounds hd x n).2.1))
    rw [(detuned_log_sum hd x).2] at nn
    have V := mul_le_mul_of_nonneg_left (le_of_not_ge large) (mul_pos pi_pos kp).le
    have BR : π*k*R≤B := le_max_right _ _
    linarith only [nn,V,BR]

/-- The complete real product, with the unpaired zero at the first quantile. -/
noncomputable def fullRealProduct (d x : ℝ) :=
  ((cosh (π*x)-cosh (π*spinSite d 0))/(cosh (π*x)+cosh (π*spinSite d 0)))*
    (∏' n,detunedPair d x n)

theorem full_product_critical_envelope {d : ℝ} (hd : 39≤d) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 0≤x → |fullRealProduct d x|≤C*exp (-(2*π*d/3)*x) := by
  obtain ⟨C,cp,H⟩ := detuned_product_critical_envelope hd
  refine ⟨C,cp,fun x hx => ?_⟩
  have X := cosh_pos (π*x)
  have Y := cosh_pos (π*spinSite d 0)
  have frac : |(cosh (π*x)-cosh (π*spinSite d 0))/(cosh (π*x)+cosh (π*spinSite d 0))|≤1 := by
    rw [abs_div,abs_of_pos (add_pos X Y),div_le_one (add_pos X Y),abs_le]
    constructor <;> linarith only [X,Y]
  unfold fullRealProduct
  rw [abs_mul,abs_of_pos (detuned_product hd x).2]
  exact (mul_le_of_le_one_left (detuned_product hd x).2.le frac).trans (H x hx)

theorem real_seed_critical_tail {d : ℝ} (hd : 39≤d) : SpinlessTail (d/24) (spinSeed d) := by
  obtain ⟨C,cp,H⟩ := full_product_critical_envelope hd
  refine ⟨4*C,(by positivity),?_⟩
  intro E _
  let x := √(3*E/d)
  have h := H x (sqrt_nonneg _)
  have ch := cosh_pos (π*x/2)
  have ep : exp (π*x/2)≤2*cosh (π*x/2) := by rw [cosh_eq]; linarith only [exp_pos (-(π*x/2))]
  have q := pow_le_pow_left₀ (exp_pos _).le ep 2
  rw [sq (exp _),←exp_add,show π*x/2+π*x/2=π*x by ring] at q
  have fac : 1/(cosh (π*x/2))^2 ≤ 4*exp (-(π*x)) := by
    rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (sq_pos_of_pos ch) (exp_pos _)]
    linarith only [q,show (2*cosh (π*x/2))^2=4*cosh (π*x/2)^2 by ring]
  rw [show 24*(d/24)=d by ring]
  change |fullRealProduct d x/(cosh (π*x/2))^2|≤4*C*exp (-(d*(2*π/3)+π)*x)
  rw [abs_div,abs_of_pos (sq_pos_of_pos ch),div_eq_mul_inv,←one_div]
  have I := mul_le_mul h fac (one_div_nonneg.mpr (sq_nonneg _)) (mul_pos cp (exp_pos _)).le
  apply I.trans_eq
  rw [show (C*exp (-(2*π*d/3)*x))*(4*exp (-(π*x)))=
    (4*C)*(exp (-(2*π*d/3)*x)*exp (-(π*x))) by ring,←exp_add]
  congr 2; ring

/-- After the real estimate, the exact exponential tail for the negative
projection is equivalent to that of its Hankel return. -/
theorem projected_tail_iff_return_tail {d : ℝ} (hd : 39≤d) :
    SpinlessTail (d/24) (projectedSeed d) ↔ SpinlessTail (d/24) (spinTransform (spinSeed d)) := by
  obtain ⟨C,cp,H⟩ := real_seed_critical_tail hd
  constructor <;> rintro ⟨A,ap,F⟩
  · refine ⟨C+2*A,by positivity,?_⟩
    intro E hE
    have eq : spinTransform (spinSeed d) E=spinSeed d E-2*projectedSeed d E := by unfold projectedSeed; ring
    have N : |spinSeed d E-2*projectedSeed d E|≤|spinSeed d E|+|2*projectedSeed d E| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (spinSeed d E) (-(2*projectedSeed d E))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at N
    rw [eq]
    linarith only [N,H E hE,F E hE]
  · refine ⟨(C+A)/2,by positivity,?_⟩
    intro E hE
    unfold projectedSeed
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have N : |spinSeed d E-spinTransform (spinSeed d) E|≤|spinSeed d E|+|spinTransform (spinSeed d) E| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (spinSeed d E) (-(spinTransform (spinSeed d) E))
    linarith only [N,H E hE,F E hE]

end ModularTwelve
