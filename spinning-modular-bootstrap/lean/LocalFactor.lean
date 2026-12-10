import SiteDiscrepancy
import WitnessProduct

namespace ModularTwelve
open Real Set Filter
open scoped Topology

private theorem site_to_top {d : ℝ} (hd : 0<d) : Tendsto (spinSite d) atTop atTop := by
  have H := (site_decay hd).tendsto_atTop_zero
  apply tendsto_atTop.2
  intro r
  filter_upwards [H.eventually_lt_const (exp_pos (-(π*r)))] with n hn
  have b := exp_lt_exp.mp hn
  exact le_of_lt ((mul_lt_mul_iff_right₀ pi_pos).mp (neg_lt_neg_iff.mp b))

theorem site_detuning_limit {d : ℝ} (hd : 0<d) :
    Tendsto (fun n : ℕ => (spinSite d (n+1)-spinSite d n)/4) atTop (𝓝 0) := by
  have top : Tendsto (fun n => d*(spinSite d n-spinEdge)) atTop atTop := by
    simpa only [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-spinEdge) (site_to_top hd)).const_mul_atTop hd
  have upper : Tendsto (fun n => (3/8:ℝ)/(d*(spinSite d n-spinEdge))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp top).const_mul (3/8:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall (fun n => by have H := (spin_site_spacing hd n).1; linarith only [H])
  · apply Eventually.of_forall
    intro n
    have H := local_site_spacing hd n
    apply (le_div_iff₀ (mul_pos hd (sub_pos.mpr (spin_site_spec hd n).1))).2
    linarith only [H]

private theorem pair_scaled (x s δ : ℝ) :
    let w := exp (-2*π*x)
    let r := exp (π*s)
    let a := (r+w/r)*cos (π*δ)
    let b := (r-w/r)*sin (π*δ)
    sitePair x (x+s) δ=((1+w-a)^2+b^2)/((1+w+a)^2+b^2) := by
  dsimp only
  let M := 2*exp (-(π*x))
  have mp : M≠0 := (show 0<M by dsimp [M]; positivity).ne'
  have X : M*cosh (π*x)=1+exp (-2*π*x) := by
    rw [show -2*π*x= -(π*x)+ -(π*x) by ring,exp_add,cosh_eq]
    dsimp [M]; rw [exp_neg]; field_simp
  have scaled : M*cosh (π*(x+s))=exp (π*s)+exp (-2*π*x)/exp (π*s) ∧
      M*sinh (π*(x+s))=exp (π*s)-exp (-2*π*x)/exp (π*s) := by
    dsimp [M]; rw [cosh_eq,sinh_eq,mul_add,exp_add,neg_add_rev,exp_add,
      show -2*π*x= -(π*x)+ -(π*x) by ring,exp_add]
    simp only [exp_neg]; constructor <;> field_simp
  unfold sitePair
  dsimp only
  rw [←X,←scaled.1,←scaled.2]
  have eq (u a b : ℝ) : ((M*u-M*a)^2+(M*b)^2)=M^2*((u-a)^2+b^2) := by ring
  have eq' (u a b : ℝ) : ((M*u+M*a)^2+(M*b)^2)=M^2*((u+a)^2+b^2) := by ring
  simp_rw [mul_assoc M (cosh _),mul_assoc M (sinh _)]
  rw [eq,eq',mul_div_mul_left _ _ (pow_ne_zero _ mp)]

/-- Microscopic real factors at a fixed macroscopic displacement. The detuning may
vary along any filter and is only required to tend to zero. -/
theorem translated_pair_limit {ι : Type*} {l : Filter ι} {x s δ : ι → ℝ} {u : ℝ}
    (hx : Tendsto x l atTop) (hs : Tendsto s l (𝓝 u)) (hd : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => sitePair (x i) (x i+s i) (δ i)) l (𝓝 (((1-exp (π*u))/(1+exp (π*u)))^2)) := by
  have w : Tendsto (fun i => exp (-2*π*x i)) l (𝓝 0) :=
    tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (show -2*π<0 from mul_neg_of_neg_of_pos (by norm_num) pi_pos))
  have r := (continuous_exp.tendsto _).comp (hs.const_mul π)
  have a := (r.add (w.div r (exp_pos _).ne')).mul ((continuous_cos.tendsto _).comp (hd.const_mul π))
  have b := (r.sub (w.div r (exp_pos _).ne')).mul ((continuous_sin.tendsto _).comp (hd.const_mul π))
  simp only [zero_div,add_zero,sub_zero,mul_zero,cos_zero,sin_zero,mul_one] at a b
  have t := w.const_add 1
  rw [add_zero] at t
  have den : (1+exp (π*u))^2+0^2≠0 := by positivity
  have H := (((t.sub a).pow 2).add (b.pow 2)).div (((t.add a).pow 2).add (b.pow 2)) den
  simp only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero,←div_pow] at H
  exact H.congr (fun i => (pair_scaled _ _ _).symm)

/-- Uniform upper comparison for every actual detuned pair whose site lies in a
fixed translated window, with arbitrary positive slack. -/
theorem real_window_factor_bound {d a b M ε : ℝ} (hd : 0<d) (ep : 0<ε)
    (upper : ∀ u∈Icc a b, ((1-exp (π*u))/(1+exp (π*u)))^2≤M) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, spinSite d (n+1)-x∈Icc a b → detunedPair d x n≤M+ε := by
  by_contra failure
  have bad := frequently_atTop.1 (show ∃ᶠ x : ℝ in atTop,¬∀ n : ℕ,spinSite d (n+1)-x∈Icc a b → detunedPair d x n≤M+ε by simpa only [Filter.Frequently,not_not] using failure)
  have sel (j : ℕ) : ∃ x : ℝ,(j:ℝ)≤x ∧ ∃ n : ℕ,spinSite d (n+1)-x∈Icc a b ∧ M+ε<detunedPair d x n := by
    obtain ⟨x,hx,hn⟩ := bad (j:ℝ)
    push Not at hn
    exact ⟨x,hx,hn⟩
  choose x grow n window fail using sel
  let t (j : ℕ) := spinSite d (n j+1)-x j
  have xt : Tendsto x atTop atTop := tendsto_atTop_mono grow tendsto_natCast_atTop_atTop
  obtain ⟨u,hu,φ,mono,conv⟩ := isCompact_Icc.tendsto_subseq (x:=t) window
  let idx (j : ℕ) := n (φ j)+1
  have ytop : Tendsto (fun j => spinSite d (idx j)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [(xt.comp mono.tendsto_atTop).eventually_ge_atTop (B-a)] with j hj
    have w := (window (φ j)).1
    change B-a≤x (φ j) at hj
    dsimp only [idx]
    linarith only [w,hj]
  have inds : Tendsto idx atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [ytop.eventually_ge_atTop (spinSite d N)] with j hj
    by_contra h
    have mo : StrictMono (spinSite d) := strictMono_nat_of_lt_succ (fun m => sub_pos.mp (spin_site_spacing hd m).1)
    exact (mo (lt_of_not_ge h)).not_ge hj
  have H := translated_pair_limit (xt.comp mono.tendsto_atTop) conv ((site_detuning_limit hd).comp inds)
  have eq (j : ℕ) : sitePair ((x ∘ φ) j) ((x ∘ φ) j+(t ∘ φ) j)
      ((spinSite d (idx j+1)-spinSite d (idx j))/4)=detunedPair d (x (φ j)) (n (φ j)) := by
    simp [t,idx,detunedPair]
  have C := H.congr eq
  have lim := C.eventually_lt_const (show ((1-exp (π*u))/(1+exp (π*u)))^2<M+ε from (upper u hu).trans_lt (lt_add_of_pos_right M ep))
  obtain ⟨j,hj⟩ := lim.exists
  exact hj.not_ge (le_of_lt (fail (φ j)))

end ModularTwelve

