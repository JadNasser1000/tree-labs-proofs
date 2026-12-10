import CutMesh

namespace ModularTwelve.Cut
open Real Set Filter MeasureTheory
open scoped Topology

noncomputable def rate : ℝ := 2*π/3

/-- Fixed trial parameters chosen before sending the physical charge to infinity. -/
structure Profile where
  left : ℝ
  right : ℝ
  lo : ℝ
  hi : ℝ
  zero : ℝ
  height : ℝ
  gamma : ℝ
  positive : 0<height
  small : height≤1/3
  gap : 0<gamma
  edge_lt : spinEdge<lo
  width : lo<hi
  before_zero : hi<zero
  far : ∀ x : ℝ,zero≤x → (rate-gamma/2)*x≤potential (cos (π*height)) left right x
  near : ∀ x : ℝ,x∈Icc lo hi → potential (cos (π*height)) left right x≤(rate-3*gamma)*x

private theorem potential_le_deleted_singular {q x l r : ℝ} (hx : spinEdge≤x) (el : spinEdge<l) (hq : q∈Ico 0 1) :
    potential q l r x+(∫ y in Icc l r,density y*kernel 1 x y)≤rate*x := by
  have hi := singular_band_integrable hx
  have full := split_hole (q:=1) (r:=r) el hi
  rw [singular_band_mass hx] at full
  have cv : IntegrableOn (fun y => density y*retained 1 l r x y) (Ioi spinEdge) := by
    have eq (y : ℝ) : density y*retained 1 l r x y=(Icc l r)ᶜ.indicator (fun y => density y*kernel 1 x y) y := by
      simp only [retained,Set.indicator_apply,mem_compl_iff]; split_ifs <;> simp_all
    simp_rw [eq]; exact hi.indicator measurableSet_Icc.compl
  have cmp : potential q l r x≤potential 1 l r x := by
    apply integral_mono_ae (retained_integrable hx hq _ _) cv
    have atom (a : ℝ) : ∀ᵐ y : ℝ ∂volume,y∉({a}:Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [ae_restrict_of_ae (atom x),ae_restrict_of_ae (atom (-x)),
      ae_restrict_mem (μ:=volume) (s:=Ioi spinEdge) measurableSet_Ioi] with y n m hy
    apply mul_le_mul_of_nonneg_left _ (density_bounds (le_of_lt hy)).1
    unfold retained; split_ifs
    · rfl
    · exact add_le_add (smooth_loss_order hq (show x-y≠0 from fun e => n (show y=x by linarith only [e]))).2
        (smooth_loss_order hq (show x+y≠0 from fun e => m (show y= -x by linarith only [e]))).2
  unfold rate; linarith only [full,cmp]

/-- For any exterior threshold above the edge, the width and detuning can
be chosen with arbitrarily small rate loss. The two real estimates hold on
their whole stated sets at once. -/
theorem choose_profile {b δ : ℝ} (be : spinEdge<b) (de : 0<δ) :
    ∃ P : Profile,P.zero<b ∧ P.gamma<δ := by
  let e := spinEdge
  let p := (2*e+b)/3
  let z := (e+2*b)/3
  let v := (b-e)/12
  have vp : 0<v := by dsimp [v,e]; linarith only [be]
  have we : spinEdge<p-v := by dsimp [p,v,e]; linarith only [be]
  have wz : p+v<z := by dsimp [p,v,z,e]; linarith only [be]
  have edge : 0<spinEdge := half_pos critical_slit_value.1
  have pv : 0<p+v := by linarith only [we,edge,vp]
  obtain ⟨C,cp,F⟩ := far_hole_loss we wz vp
  let m := (2/3:ℝ)*(p-v-spinEdge)
  have mp : 0<m := mul_pos (by norm_num) (sub_pos.mpr we)
  have mul2 : Tendsto (fun w : ℝ => 2*w) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((show Continuous (fun w : ℝ => 2*w) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t); exact mul_pos two_pos ht
  have high := (singular_at_origin.comp mul2).eventually_gt_atTop (3*(C+1)*(p+v)/m)
  have ceiling : 0<min v (δ/(2*(C+1))) := lt_min vp (div_pos de (by positivity))
  obtain ⟨w,hw,H⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0,u∈Ioo 0 (min v (δ/(2*(C+1)))) from Ioo_mem_nhdsGT ceiling).and high).exists
  have wpos := hw.1
  have wv := hw.2.trans_le (min_le_left _ _)
  have wδ := hw.2.trans_le (min_le_right _ _)
  let γ := 2*(C+1)*w
  have γp : 0<γ := by dsimp [γ]; positivity
  obtain ⟨η,hη,ηs,approx⟩ := smoothing_uniform_on_band wpos
  let q := cos (π*η)
  have hq : q∈Ico 0 1 := shape_cosine ⟨1,one_pos,η,hη,ηs,p-w,p+w,z⟩
  have far (x : ℝ) (zx : z≤x) : (rate-γ/2)*x ≤ potential q (p-w) (p+w) x := by
    have xe : spinEdge≤x := by linarith only [we,wz,vp,zx]
    have A := approx x xe
    have B := F w wpos wv.le q hq x zx
    have S := split_hole (r:=p+w) (by linarith only [we,wv] : spinEdge<p-w) (smooth_band_integrable xe hq)
    change (rate-w)*x≤(∫ y in Ioi spinEdge,density y*kernel q x y) at A
    dsimp only [γ]; linarith only [A,B,S]
  have near (x : ℝ) (xx : x∈Icc (p-w/2) (p+w/2)) : potential q (p-w) (p+w) x ≤ (rate-3*γ)*x := by
    have xe : spinEdge≤x := by linarith only [we,xx.1,wv,wpos]
    have L := near_hole_loss we wpos wv.le xx
    have S := potential_le_deleted_singular (r:=p+w) xe (by linarith only [we,wv] : spinEdge<p-w) hq
    change 3*(C+1)*(p+v)/m<smoothLoss 1 (2*w) at H
    have X := mul_le_mul_of_nonneg_left ((div_lt_iff₀ mp).mp H).le (show 0≤2*w by positivity)
    have tail := mul_le_mul_of_nonneg_left (by linarith only [xx.2,wv,wpos] : x≤p+v) (show 0≤3*γ by positivity)
    change 2*w*m*smoothLoss 1 (2*w)≤_ at L
    dsimp only [γ] at tail ⊢; linarith only [L,S,X,tail]
  refine ⟨⟨p-w,p+w,p-w/2,p+w/2,z,η,γ,hη,ηs,γp,by linarith only [we,wv,wpos],
    by linarith only [wpos],by linarith only [wz,wv,wpos],far,near⟩,?_,?_⟩
  · dsimp [z,e]; linarith only [be]
  · have small := (lt_div_iff₀ (show 0<2*(C+1) by positivity)).mp wδ
    dsimp [γ]; linarith only [small]

end ModularTwelve.Cut
