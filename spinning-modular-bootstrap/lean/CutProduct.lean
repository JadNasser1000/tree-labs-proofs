import EnvelopeKernel
import WitnessComplexSeed

namespace ModularTwelve.Cut
open Real Set Filter
open scoped Topology ComplexConjugate

structure Comb where
  d : ℝ
  dp : 0<d
  height : ℝ
  positive : 0<height
  small : height≤1/3
  left : ℝ
  right : ℝ
  zero : ℝ

noncomputable def node (A : Comb) (n : ℕ) : ℂ :=
  ⟨cosh (π*spinSite A.d n)*cos (π*A.height),sinh (π*spinSite A.d n)*sin (π*A.height)⟩

private theorem site_re (A : Comb) (n : ℕ) :
    0<(node A n).re ∧ exp (π*spinSite A.d n)≤4*(node A n).re := by
  let y := spinSite A.d n
  have cb : 1/2≤cos (π*A.height) := by
    rw [←cos_pi_div_three]
    have p := A.positive
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [pi_pos])
    linarith only [mul_le_mul_of_nonneg_left A.small pi_pos.le]
  have pr := cosh_pos (π*y)
  have eb : exp (π*y)≤2*cosh (π*y) := by rw [cosh_eq]; linarith only [exp_pos (-(π*y))]
  change 0<cosh (π*y)*cos (π*A.height) ∧ exp (π*y)≤4*(cosh (π*y)*cos (π*A.height))
  exact ⟨mul_pos pr (by linarith only [cb]),by linarith only [eb,mul_le_mul_of_nonneg_left cb pr.le]⟩

private noncomputable def factor (X z : ℂ) := (X-z)/(X+conj z)
private noncomputable def raw (A : Comb) (X : ℂ) (n : ℕ) := factor X (node A n)*factor X (conj (node A n))
noncomputable def pair (A : Comb) (X : ℂ) (n : ℕ) := if spinSite A.d n∈Icc A.left A.right then 1 else raw A X n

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

private theorem pair_close (A : Comb) {X : ℂ} (hx : 0≤X.re) (n : ℕ) :
    ‖raw A X n-1‖≤16*‖X‖*exp (-(π*spinSite A.d n)) := by
  let z := node A n
  obtain ⟨zp,eb⟩ := site_re A n
  have dc := den_ne hx (z:=z) zp
  have dc' := den_ne hx (z:=conj z) (by simpa using zp)
  have e : raw A X n-1= -(4*(z.re:ℂ)*X)/((X+conj z)*(X+z)) := by
    unfold raw factor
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
  change exp (π*spinSite A.d n)≤4*z.re at eb
  nlinarith only [mul_le_mul_of_nonneg_right D (mul_nonneg (by norm_num : (0:ℝ)≤16) (norm_nonneg X)),
    mul_le_mul_of_nonneg_right eb (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) zp.le) (norm_nonneg X))]

private theorem pair_diff (A : Comb) (n : ℕ) {X : ℂ} (hx : 0≤X.re) :
    DifferentiableAt ℂ (fun w => raw A w n) X := by
  let z := node A n
  have z0 := (site_re A n).1
  have left := (differentiableAt_id.sub_const z).div (differentiableAt_id.add_const (conj z)) (den_ne hx (by simpa using z0))
  have right := (differentiableAt_id.sub_const (conj z)).div (differentiableAt_id.add_const (conj (conj z))) (den_ne hx (by simpa using z0))
  exact left.mul right

noncomputable def product (A : Comb) (X : ℂ) := ∏' n,pair A X n

private theorem kept_close (A : Comb) {X : ℂ} (hx : 0≤X.re) (n : ℕ) :
    ‖pair A X n-1‖≤16*‖X‖*exp (-(π*spinSite A.d n)) := by
  unfold pair; split_ifs
  · simp
    positivity
  · exact pair_close A hx n

private theorem kept_diff (A : Comb) (n : ℕ) {X : ℂ} (hx : 0≤X.re) :
    DifferentiableAt ℂ (fun w => pair A w n) X := by
  unfold pair; split_ifs
  · exact differentiableAt_const _
  · exact pair_diff A n hx

private theorem compact_pair_limit (A : Comb) {K : Set ℂ} (hc : IsCompact K)
    (hk : ∀ X∈K, 0≤X.re) : TendstoUniformlyOn
    (fun n X => ∏ i ∈ Finset.range n,pair A X i) (product A) atTop K := by
  obtain ⟨R,hR⟩ := hc.bddAbove_image continuous_norm.continuousOn
  let u (n : ℕ) := 16*R*exp (-(π*spinSite A.d n))
  let f (n : ℕ) (X : ℂ) := pair A X n-1
  have sm : Summable u := (site_decay A.dp).mul_left _
  have h := Summable.hasProdUniformlyOn_nat_one_add (K:=K) (f:=f) hc sm (Eventually.of_forall (fun n X hX =>
    (kept_close A (hk X hX) n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR ⟨X,hX,rfl⟩)
      (by norm_num : (0:ℝ)≤16)) (exp_pos _).le))) (fun n X hX =>
        ((kept_diff A n (hk X hX)).continuousAt.sub continuousAt_const).continuousWithinAt)
  have eq (n X) : 1+f n X=pair A X n := by dsimp [f]; ring
  simp_rw [eq] at h
  exact h.tendstoUniformlyOn_finsetRange

theorem complex_site_product_holomorphic (A : Comb) :
    DifferentiableOn ℂ (product A) {X : ℂ | 0<X.re} := by
  let U := {X : ℂ | 0<X.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h : TendstoLocallyUniformlyOn (fun n X => ∏ i ∈ Finset.range n,pair A X i) (product A) atTop U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact op).2 (fun K sub hc => compact_pair_limit A hc (fun X hX => (show 0<X.re from sub hX).le))
  apply h.differentiableOn (Eventually.of_forall (fun n => ?_)) op
  exact DifferentiableOn.fun_finsetProd (fun i _ X hx => (kept_diff A i (show 0<X.re from hx).le).differentiableWithinAt)

theorem complex_site_product_norm (A : Comb) {X : ℂ} (hx : 0≤X.re) :
    ‖product A X‖≤1 := by
  have h := (compact_pair_limit A (isCompact_singleton (x:=X)) (by simpa using hx)).tendsto_at (mem_singleton X)
  apply le_of_tendsto h.norm
  filter_upwards with n
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  unfold pair; split_ifs
  · simp
  rw [raw,norm_mul]
  have z := (site_re A i).1
  exact (mul_le_of_le_one_right (norm_nonneg _) (factor_norm hx (by simpa using z))).trans (factor_norm hx z)

noncomputable def halfPlane (A : Comb) (X : ℂ) :=
  factor X ((cosh (π*A.zero):ℝ):ℂ)*product A X*(2/(1+X))

theorem half_plane_seed_holomorphic (A : Comb) :
    DifferentiableOn ℂ (halfPlane A) {X : ℂ | 0<X.re} := by
  intro X hx
  let z : ℂ := (cosh (π*A.zero):ℝ)
  have y : 0<z.re := cosh_pos _
  have pos : 0<X.re := hx
  have de : (1:ℂ)+X≠0 := by rw [add_comm]; exact den_ne pos.le (by simp)
  have f := (differentiableAt_id.sub_const z).div (differentiableAt_id.add_const (conj z)) (den_ne pos.le (by simpa using y))
  exact (f.differentiableWithinAt.mul (complex_site_product_holomorphic A X hx)).mul
    ((differentiableWithinAt_const (2:ℂ)).div ((differentiableWithinAt_const (1:ℂ)).add differentiableWithinAt_id) de)

theorem half_plane_seed_bound (A : Comb) {X : ℂ} (hx : 0≤X.re) :
    ‖halfPlane A X‖≤2/‖1+X‖ := by
  unfold halfPlane
  rw [norm_mul,norm_mul,norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  apply mul_le_of_le_one_left (by positivity)
  exact (mul_le_of_le_one_right (norm_nonneg _) (complex_site_product_norm A hx)).trans
    (factor_norm hx (cosh_pos _))

private theorem real_raw (A : Comb) (x : ℝ) (n : ℕ) :
    raw A ((cosh (π*x):ℝ):ℂ) n=(sitePair x (spinSite A.d n) A.height:ℂ) := by
  let X := cosh (π*x)
  let z := node A n
  have quot (w : ℂ) : ((X:ℂ)-w)*((X:ℂ)-conj w)=(((X-w.re)^2+w.im^2:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im] <;> ring
  have pos (w : ℂ) : ((X:ℂ)+conj w)*((X:ℂ)+w)=(((X+w.re)^2+w.im^2:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im] <;> ring
  change ((X:ℂ)-z)/((X:ℂ)+conj z)*(((X:ℂ)-conj z)/((X:ℂ)+conj (conj z)))=_
  rw [starRingEnd_self_apply,div_mul_div_comm,quot,pos,←Complex.ofReal_div]
  rfl


noncomputable def realPair (A : Comb) (x : ℝ) (n : ℕ) :=
  if spinSite A.d n∈Icc A.left A.right then 1 else sitePair x (spinSite A.d n) A.height

theorem real_pair (A : Comb) (x : ℝ) (n : ℕ) :
    pair A (cosh (π*x):ℝ) n=(realPair A x n:ℂ) := by
  unfold pair realPair; split_ifs
  · norm_num
  · exact real_raw A x n

theorem product_real (A : Comb) (x : ℝ) :
    product A (cosh (π*x):ℝ)=(∏' n,realPair A x n:ℝ) := by
  have summ : Multipliable (realPair A x) := by
    have b : Summable (fun n : ℕ => ‖realPair A x n-1‖) := by
      apply ((site_decay A.dp).mul_left (16*‖((cosh (π*x):ℝ):ℂ)‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro n
      have v := kept_close A (show 0≤(((cosh (π*x):ℝ):ℂ)).re from (cosh_pos _).le) n
      rw [real_pair,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real] at v; exact v
    simpa only [add_sub_cancel_left,add_sub_cancel,add_sub_cancel_right,show ∀ z : ℝ,1+(z-1)=z by intro z; ring] using (multipliable_one_add_of_summable b)
  have reprod := (summ.map_tprod Complex.ofRealHom Complex.continuous_ofReal)
  unfold product
  simp_rw [real_pair]
  exact reprod.symm

noncomputable def realSeed (A : Comb) (x : ℝ) := (halfPlane A (cosh (π*x):ℝ)).re

theorem real_seed_formula (A : Comb) (x : ℝ) :
    realSeed A x = (cosh (π*x)-cosh (π*A.zero))/(cosh (π*x)+cosh (π*A.zero))*
      (∏' n,realPair A x n)*(2/(1+cosh (π*x))) := by
  unfold realSeed halfPlane factor
  rw [product_real,Complex.conj_ofReal]
  norm_cast

theorem half_plane_real (A : Comb) (x : ℝ) : halfPlane A (cosh (π*x):ℝ)=(realSeed A x:ℂ) := by
  rw [real_seed_formula]
  unfold halfPlane factor
  rw [product_real,Complex.conj_ofReal]
  push_cast; rfl

end ModularTwelve.Cut
