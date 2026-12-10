import LocalFactor

namespace ModularTwelve
open Real Set Filter
open scoped Topology

private theorem high_count {d : ℝ} (hd : 0<d) :
    Tendsto (fun x : ℝ => (siteCountBelow d x:ℝ)/x) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let R := (|B|+1)/(2*d/3)
  have rp : 0<R := by dsimp [R]; positivity
  have rate : (2*d/3)*(0-(-R))=|B|+1 := by dsimp [R]; field_simp; ring
  have L := translated_count_limit hd (a:=-R) (b:=0) (by linarith)
  rw [rate] at L
  filter_upwards [L.eventually_const_lt (show B < |B|+1 by linarith [le_abs_self B]),eventually_gt_atTop (0:ℝ)] with x h hx
  rw [add_zero] at h
  exact h.le.trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hx.le)

private theorem signed_count_limit {d : ℝ} (hd : 0<d) (t : ℝ) :
    Tendsto (fun x : ℝ => ((siteCountBelow d (x+t):ℝ)-(siteCountBelow d x:ℝ))/x) atTop (𝓝 ((2*d/3)*t)) := by
  rcases le_total 0 t with ht|ht
  · simpa only [add_zero,sub_zero] using translated_count_limit hd ht
  · have H := (translated_count_limit hd ht).neg
    simp only [add_zero,zero_sub,mul_neg,neg_neg,←neg_div,neg_sub] at H
    exact H

noncomputable def sampledIndex (d x t : ℝ) := ⌊(siteCountBelow d x:ℝ)+(2*d/3)*x*t⌋₊

theorem sampled_index_valid {d : ℝ} (hd : 0<d) (t : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0≤(siteCountBelow d x:ℝ)+(2*d/3)*x*t := by
  filter_upwards [(high_count hd).eventually_ge_atTop (-((2*d/3)*t)),eventually_gt_atTop (0:ℝ)] with x h hx
  have H := (le_div_iff₀ hx).mp h
  linarith only [H]

private theorem sampled_offset {d : ℝ} (hd : 0<d) (t : ℝ) :
    Tendsto (fun x : ℝ => (((sampledIndex d x t+1:ℕ):ℝ)-(siteCountBelow d x:ℝ))/x) atTop (𝓝 ((2*d/3)*t)) := by
  let k := 2*d/3*t
  have U : Tendsto (fun x : ℝ => k+1/x) atTop (𝓝 k) := by simpa [one_div] using tendsto_inv_atTop_zero.const_add k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=k)) U
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change k≤_
    rw [le_div_iff₀ hx,Nat.cast_add,Nat.cast_one]
    have H := Nat.lt_floor_add_one ((siteCountBelow d x:ℝ)+(2*d/3)*x*t)
    dsimp [sampledIndex,k]; linarith only [H]
  · filter_upwards [sampled_index_valid hd t,eventually_gt_atTop (0:ℝ)] with x h hx
    rw [add_div' 1 k x hx.ne',div_le_div_iff_of_pos_right hx,Nat.cast_add,Nat.cast_one]
    have H := Nat.floor_le h
    dsimp [sampledIndex,k]; linarith only [H]

/-- A prescribed quantile selected at translated counting coordinate t has
physical displacement tending to t, including on the negative side. -/
theorem sampled_site_limit {d : ℝ} (hd : 0<d) (t : ℝ) :
    Tendsto (fun x : ℝ => spinSite d (sampledIndex d x t+1)-x) atTop (𝓝 t) := by
  have k : 0<2*d/3 := by positivity
  have n := sampled_offset hd t
  apply tendsto_order.2
  constructor
  · intro v hv
    have le := (signed_count_limit hd v).eventually_lt n (mul_lt_mul_of_pos_left hv k)
    filter_upwards [le,eventually_ge_atTop (spinEdge-v),eventually_gt_atTop (0:ℝ)] with x h e hx
    have diff := (div_lt_div_iff_of_pos_right hx).mp h
    have nn : siteCountBelow d (x+v) < sampledIndex d x t+1 := by exact_mod_cast (sub_lt_sub_iff_right _).mp diff
    have low := lt_of_not_ge (fun hs => (nn.not_ge ((site_index_below hd (show spinEdge≤x+v by linarith only [e]) _).2 hs).le))
    linarith only [low]
  · intro v hv
    let u := (t+v)/2
    have ut : t<u := by dsimp [u]; linarith
    have uv : u<v := by dsimp [u]; linarith
    have below := n.eventually_lt (signed_count_limit hd u) (mul_lt_mul_of_pos_left ut k)
    filter_upwards [below,eventually_ge_atTop (spinEdge-u),eventually_gt_atTop (0:ℝ)] with x h e hx
    have diff := (div_lt_div_iff_of_pos_right hx).mp h
    have nn : sampledIndex d x t+1<siteCountBelow d (x+u) := by exact_mod_cast (sub_lt_sub_iff_right _).mp diff
    have hi := (site_index_below hd (show spinEdge≤x+u by linarith only [e]) _).1 nn
    linarith only [hi,uv]

theorem sampled_pair_limit {d : ℝ} (hd : 0<d) (t : ℝ) :
    Tendsto (fun x : ℝ => detunedPair d x (sampledIndex d x t)) atTop (𝓝 (((1-exp (π*t))/(1+exp (π*t)))^2)) := by
  let n (x : ℝ) := sampledIndex d x t+1
  let u (x : ℝ) := spinSite d (n x)-x
  have ut : Tendsto u atTop (𝓝 t) := sampled_site_limit hd t
  have yt : Tendsto (fun x : ℝ => spinSite d (n x)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [ut.eventually_const_lt (show t-1<t by linarith),eventually_ge_atTop (B-t+1)] with x h hx
    dsimp only [u] at h
    linarith only [h,hx]
  have nt : Tendsto n atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [yt.eventually_ge_atTop (spinSite d N)] with x h
    by_contra! hn
    have mo : StrictMono (spinSite d) := strictMono_nat_of_lt_succ (fun m => sub_pos.mp (spin_site_spacing hd m).1)
    exact (mo hn).not_ge h
  have p := translated_pair_limit ((tendsto_id : Tendsto id (atTop (α:=ℝ)) atTop)) ut ((site_detuning_limit hd).comp nt)
  apply p.congr
  intro x
  simp [n,u,detunedPair]

end ModularTwelve

