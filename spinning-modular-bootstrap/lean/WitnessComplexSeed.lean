import WitnessSeed
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace ModularTwelve
open Real Set Filter
open scoped Topology ComplexConjugate

noncomputable def pairedSite (d : ℝ) (n : ℕ) : ℂ :=
  let y := spinSite d (n+1)
  let δ := (spinSite d (n+2)-y)/4
  ⟨cosh (π*y)*cos (π*δ),sinh (π*y)*sin (π*δ)⟩

private theorem site_re {d : ℝ} (hd : 39≤d) (n : ℕ) :
    0<(pairedSite d n).re ∧ exp (π*spinSite d (n+1))≤4*(pairedSite d n).re := by
  let y := spinSite d (n+1)
  let δ := (spinSite d (n+2)-y)/4
  have dp : 0<d := by linarith
  have h := spin_site_spacing dp (n+1)
  have up : √(3/d)≤1 := Real.sqrt_le_one.mpr ((div_le_one dp).2 (by linarith))
  have delta : 0≤δ := by dsimp [δ,y]; linarith only [h.1]
  have cb : 1/2≤cos (π*δ) := by
    rw [←cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    dsimp only [δ,y]; nlinarith only [mul_le_mul_of_nonneg_left (h.2.trans up) pi_pos.le,pi_pos]
  have pr := cosh_pos (π*y)
  have eb : exp (π*y)≤2*cosh (π*y) := by rw [cosh_eq]; linarith [exp_pos (-(π*y))]
  change 0<cosh (π*y)*cos (π*δ) ∧ exp (π*y)≤4*(cosh (π*y)*cos (π*δ))
  exact ⟨mul_pos pr (by linarith),by nlinarith only [eb,mul_le_mul_of_nonneg_left cb pr.le]⟩

private noncomputable def factor (X z : ℂ) := (X-z)/(X+conj z)
noncomputable def complexPair (d : ℝ) (X : ℂ) (n : ℕ) :=
  factor X (pairedSite d n)*factor X (conj (pairedSite d n))

private theorem den_ne {X z : ℂ} (hX : 0≤X.re) (hz : 0<z.re) : X+z≠0 := by
  intro e
  have r := congrArg Complex.re e
  simp only [Complex.add_re,Complex.zero_re] at r
  linarith

private theorem factor_norm {X z : ℂ} (hX : 0≤X.re) (hz : 0<z.re) : ‖factor X z‖≤1 := by
  rw [factor,norm_div,div_le_one (norm_pos_iff.mpr (den_ne hX (by simpa using hz)))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im]
  nlinarith only [mul_nonneg hX hz.le]

private theorem pair_close {d : ℝ} (hd : 39≤d) {X : ℂ} (hx : 0≤X.re) (n : ℕ) :
    ‖complexPair d X n-1‖≤16*‖X‖*exp (-(π*spinSite d (n+1))) := by
  let z := pairedSite d n
  obtain ⟨zp,eb⟩ := site_re hd n
  have dc := den_ne hx (z:=z) zp
  have dc' := den_ne hx (z:=conj z) (by simpa using zp)
  have e : complexPair d X n-1= -(4*(z.re:ℂ)*X)/((X+conj z)*(X+z)) := by
    unfold complexPair factor
    change (X-z)/(X+conj z)*((X-conj z)/(X+conj (conj z)))-1=_
    simp only [starRingEnd_self_apply]
    field_simp [dc,dc']
    have conjre := Complex.add_conj z
    push_cast at conjre
    linear_combination -2*X*conjre
  have lo (w : ℂ) (hp : w.re=z.re) : z.re≤‖X+w‖ := by
    apply le_trans _ (Complex.re_le_norm _); rw [Complex.add_re,hp]; linarith
  have D := mul_le_mul (lo (conj z) (by simp)) (lo z rfl) zp.le (norm_nonneg _)
  rw [e,norm_div,norm_neg,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos zp,
    show ‖(4:ℂ)‖=(4:ℝ) by norm_num,exp_neg,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr dc') (norm_pos_iff.mpr dc)) (exp_pos _)).mpr
  change exp (π*spinSite d (n+1))≤4*z.re at eb
  nlinarith only [mul_le_mul_of_nonneg_right D (mul_nonneg (by norm_num : (0:ℝ)≤16) (norm_nonneg X)),
    mul_le_mul_of_nonneg_right eb (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) zp.le) (norm_nonneg X))]

private theorem pair_diff {d : ℝ} (hd : 39≤d) (n : ℕ) {X : ℂ} (hx : 0≤X.re) :
    DifferentiableAt ℂ (fun w => complexPair d w n) X := by
  let z := pairedSite d n
  have z0 := (site_re hd n).1
  have left := (differentiableAt_id.sub_const z).div (differentiableAt_id.add_const (conj z)) (den_ne hx (by simpa using z0))
  have right := (differentiableAt_id.sub_const (conj z)).div (differentiableAt_id.add_const (conj (conj z))) (den_ne hx (by simpa using z0))
  exact left.mul right

noncomputable def complexSiteProduct (d : ℝ) (X : ℂ) := ∏' n,complexPair d X n

private theorem compact_pair_limit {d : ℝ} (hd : 39≤d) {K : Set ℂ} (hc : IsCompact K)
    (hk : ∀ X∈K, 0≤X.re) : TendstoUniformlyOn
    (fun n X => ∏ i ∈ Finset.range n,complexPair d X i) (complexSiteProduct d) atTop K := by
  obtain ⟨R,hR⟩ := hc.bddAbove_image continuous_norm.continuousOn
  let u (n : ℕ) := 16*R*exp (-(π*spinSite d (n+1)))
  let f (n : ℕ) (X : ℂ) := complexPair d X n-1
  have sm : Summable u := ((summable_nat_add_iff 1).2 (site_decay (by linarith : 0<d))).mul_left _
  have h := Summable.hasProdUniformlyOn_nat_one_add (K:=K) (f:=f) hc sm (Eventually.of_forall (fun n X hX =>
    (pair_close hd (hk X hX) n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR ⟨X,hX,rfl⟩)
      (by norm_num : (0:ℝ)≤16)) (exp_pos _).le))) (fun n X hX =>
        ((pair_diff hd n (hk X hX)).continuousAt.sub continuousAt_const).continuousWithinAt)
  have eq (n X) : 1+f n X=complexPair d X n := by dsimp [f]; ring
  simp_rw [eq] at h
  exact h.tendstoUniformlyOn_finsetRange

theorem complex_site_product_holomorphic {d : ℝ} (hd : 39≤d) :
    DifferentiableOn ℂ (complexSiteProduct d) {X : ℂ | 0<X.re} := by
  let U := {X : ℂ | 0<X.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h : TendstoLocallyUniformlyOn (fun n X => ∏ i ∈ Finset.range n,complexPair d X i) (complexSiteProduct d) atTop U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact op).2 (fun K sub hc => compact_pair_limit hd hc (fun X hX => (show 0<X.re from sub hX).le))
  apply h.differentiableOn (Eventually.of_forall (fun n => ?_)) op
  exact DifferentiableOn.fun_finsetProd (fun i _ X hx => (pair_diff hd i (show 0<X.re from hx).le).differentiableWithinAt)

theorem complex_site_product_norm {d : ℝ} (hd : 39≤d) {X : ℂ} (hx : 0≤X.re) :
    ‖complexSiteProduct d X‖≤1 := by
  have h := (compact_pair_limit hd (isCompact_singleton (x:=X)) (by simpa using hx)).tendsto_at (mem_singleton X)
  apply le_of_tendsto h.norm
  filter_upwards with n
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [complexPair,norm_mul]
  have z := (site_re hd i).1
  exact (mul_le_of_le_one_right (norm_nonneg _) (factor_norm hx (by simpa using z))).trans (factor_norm hx z)

/-- Holomorphic half-plane representation of the entire product and its elementary outer factor. -/
noncomputable def halfPlaneSeed (d : ℝ) (X : ℂ) :=
  factor X ((cosh (π*spinSite d 0):ℝ):ℂ)*complexSiteProduct d X*(2/(1+X))

theorem half_plane_seed_holomorphic {d : ℝ} (hd : 39≤d) :
    DifferentiableOn ℂ (halfPlaneSeed d) {X : ℂ | 0<X.re} := by
  intro X hx
  let z : ℂ := (cosh (π*spinSite d 0):ℝ)
  have y : 0<z.re := cosh_pos _
  have pos : 0<X.re := hx
  have de : (1:ℂ)+X≠0 := by rw [add_comm]; exact den_ne pos.le (by simp)
  have f := (differentiableAt_id.sub_const z).div (differentiableAt_id.add_const (conj z)) (den_ne pos.le (by simpa using y))
  exact (f.differentiableWithinAt.mul (complex_site_product_holomorphic hd X hx)).mul
    ((differentiableWithinAt_const (2:ℂ)).div ((differentiableWithinAt_const (1:ℂ)).add differentiableWithinAt_id) de)

theorem half_plane_seed_bound {d : ℝ} (hd : 39≤d) {X : ℂ} (hx : 0≤X.re) :
    ‖halfPlaneSeed d X‖≤2/‖1+X‖ := by
  unfold halfPlaneSeed
  rw [norm_mul,norm_mul,norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  apply mul_le_of_le_one_left (by positivity)
  exact (mul_le_of_le_one_right (norm_nonneg _) (complex_site_product_norm hd hx)).trans
    (factor_norm hx (cosh_pos _))

private theorem real_pair (d x : ℝ) (n : ℕ) :
    complexPair d ((cosh (π*x):ℝ):ℂ) n=(detunedPair d x n:ℂ) := by
  let X := cosh (π*x)
  let z := pairedSite d n
  have quot (w : ℂ) : ((X:ℂ)-w)*((X:ℂ)-conj w)=(((X-w.re)^2+w.im^2:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im] <;> ring
  have pos (w : ℂ) : ((X:ℂ)+conj w)*((X:ℂ)+w)=(((X+w.re)^2+w.im^2:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im] <;> ring
  change ((X:ℂ)-z)/((X:ℂ)+conj z)*(((X:ℂ)-conj z)/((X:ℂ)+conj (conj z)))=_
  rw [starRingEnd_self_apply,div_mul_div_comm,quot,pos,←Complex.ofReal_div]
  rfl

theorem half_plane_seed_real {d : ℝ} (hd : 39≤d) (x : ℝ) :
    halfPlaneSeed d (cosh (π*x):ℝ)=(unprojectedSeed d x:ℂ) := by
  let X := cosh (π*x)
  let Y := cosh (π*spinSite d 0)
  let P := ∏' n,detunedPair d x n
  have pp : complexSiteProduct d (X:ℂ)=(P:ℂ) := by
    unfold complexSiteProduct
    simp_rw [show ∀ n,complexPair d (X:ℂ) n=(detunedPair d x n:ℂ) from real_pair d x]
    exact ((detuned_product hd x).1.map_tprod Complex.ofRealHom Complex.continuous_ofReal).symm
  have eq : 1+X=2*(cosh (π*x/2))^2 := by
    have t := cosh_two_mul (π*x/2)
    rw [show 2*(π*x/2)=π*x by ring] at t
    dsimp only [X]; linarith only [t,cosh_sq_sub_sinh_sq (π*x/2)]
  change ((X:ℂ)-(Y:ℂ))/((X:ℂ)+conj (Y:ℂ))*complexSiteProduct d (X:ℂ)*(2/(1+(X:ℂ)))=_
  rw [pp,Complex.conj_ofReal]
  change _=((((X-Y)/(X+Y))*P/(cosh (π*x/2))^2:ℝ):ℂ)
  norm_cast
  rw [eq]
  ring

/-- On the imaginary site axis x=iu, X=cos(πu) is real and nonnegative throughout
the closed strip. The same holomorphic seed therefore satisfies the uniform vacuum bound. -/
theorem imaginary_seed_bound {d u : ℝ} (hd : 39≤d) (hu : u∈Icc 0 (1/2:ℝ)) :
    ‖halfPlaneSeed d (cos (π*u):ℝ)‖≤2 := by
  have c : 0≤cos (π*u) := cos_nonneg_of_mem_Icc ⟨by nlinarith only [mul_nonneg pi_pos.le hu.1,pi_pos],
    by nlinarith only [mul_le_mul_of_nonneg_left hu.2 pi_pos.le]⟩
  have h := half_plane_seed_bound hd (X:=(cos (π*u):ℝ)) c
  rw [←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1+cos (π*u))] at h
  exact h.trans (div_le_self (by norm_num) (by linarith))

theorem unprojected_vacuum_nodes_bound {d : ℝ} (hd : 39≤d) :
    let h := fun u : ℝ => halfPlaneSeed d (cos (π*u):ℝ)
    ‖h (1/2)-2*h (√(1-12/d)/2)+h (√(1-24/d)/2)‖≤8 := by
  let h := fun u : ℝ => halfPlaneSeed d (cos (π*u):ℝ)
  have dp : 0<d := by linarith
  have bound (j : ℝ) (hj : 0≤j) : ‖h (√(1-j/d)/2)‖≤2 :=
    imaginary_seed_bound hd ⟨by positivity,by
      have s : √(1-j/d)≤1 := Real.sqrt_le_one.mpr (by linarith only [div_nonneg hj dp.le]); linarith⟩
  have b := imaginary_seed_bound hd (u:=1/2) ⟨by norm_num,le_rfl⟩
  change ‖h (1/2)‖≤2 at b
  have a := norm_sub_le (h (1/2)) (2*h (√(1-12/d)/2))
  rw [norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at a
  exact (norm_add_le _ _).trans (by linarith only [a,b,bound 12 (by norm_num),bound 24 (by norm_num)])

/-- Composing the holomorphic half-plane extension with cosh gives the strip continuation in x. -/
noncomputable def stripSeed (d : ℝ) (z : ℂ) := halfPlaneSeed d (Complex.cosh ((π:ℂ)*z))

private theorem strip_components (z : ℂ) :
    (Complex.cosh ((π:ℂ)*z)).re=cosh (π*z.re)*cos (π*z.im) ∧
    (Complex.cosh ((π:ℂ)*z)).im=sinh (π*z.re)*sin (π*z.im) := by
  rw [show (π:ℂ)*z=((π*z.re:ℝ):ℂ)+((π*z.im:ℝ):ℂ)*Complex.I by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]]
  rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,←Complex.ofReal_cosh,
    ←Complex.ofReal_sinh,←Complex.ofReal_sin,←Complex.ofReal_cos]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,zero_add,add_zero,and_self]

theorem strip_seed_holomorphic {d : ℝ} (hd : 39≤d) :
    DifferentiableOn ℂ (stripSeed d) {z : ℂ | |z.im|<1/2} := by
  apply (half_plane_seed_holomorphic hd).comp (by fun_prop)
  intro z hz
  have h := abs_lt.mp (show |z.im|<1/2 from hz)
  change 0<(Complex.cosh ((π:ℂ)*z)).re
  rw [(strip_components z).1]
  apply mul_pos (cosh_pos _) (cos_pos_of_mem_Ioo ⟨?_,?_⟩)
  · nlinarith only [mul_lt_mul_of_pos_left h.1 pi_pos]
  · nlinarith only [mul_lt_mul_of_pos_left h.2 pi_pos]

theorem strip_seed_real {d : ℝ} (hd : 39≤d) (x : ℝ) :
    stripSeed d (x:ℂ)=(unprojectedSeed d x:ℂ) := by
  unfold stripSeed
  rw [←Complex.ofReal_mul,←Complex.ofReal_cosh,half_plane_seed_real hd]

/-- Uniform horizontal decay on the closed half-width strip, including the two walls. -/
theorem strip_seed_decay {d : ℝ} (hd : 39≤d) {z : ℂ} (hz : |z.im|≤1/2) :
    ‖stripSeed d z‖≤4*exp (-(π*|z.re|)) := by
  let X := Complex.cosh ((π:ℂ)*z)
  let a := π*z.re
  let b := π*z.im
  obtain ⟨re,im⟩ := strip_components z
  change X.re=cosh a*cos b at re
  change X.im=sinh a*sin b at im
  have h := abs_le.mp hz
  have cb : 0≤cos b := by
    apply cos_nonneg_of_mem_Icc
    dsimp [b]; constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h.1 pi_pos.le,mul_le_mul_of_nonneg_left h.2 pi_pos.le]
  have ch := cosh_pos a
  have xb := half_plane_seed_bound hd (X:=X) (re.symm ▸ mul_nonneg ch.le cb)
  have norm : ‖1+X‖=cosh a+cos b := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,re,im]
    linear_combination (sin b)^2*(Real.sinh_sq a)+((cosh a)^2-1)*(Real.sin_sq_add_cos_sq b)
  rw [norm] at xb
  apply xb.trans
  rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (exp_pos _)]
  have e : exp (π*|z.re|)≤2*cosh a := by
    have H : exp |a|≤2*cosh |a| := by rw [cosh_eq]; linarith only [(exp_pos (-|a|)).le]
    rw [Real.cosh_abs] at H
    rwa [show π*|z.re|=|a| by dsimp [a]; rw [abs_mul,abs_of_pos pi_pos]]
  linarith

end ModularTwelve
