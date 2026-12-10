import EnvelopeProfile
import EnvelopeMesh

namespace ModularTwelve
open Real Set

noncomputable def outerConstant := 432*(spinEdge+4)+864
private theorem edge_nn : 0≤spinEdge := (half_pos critical_slit_value.1).le
theorem outerConstant_pos : 0<outerConstant := by unfold outerConstant; linarith only [edge_nn]

namespace EnvelopeMesh
variable (M : EnvelopeMesh)

/-- Loss for a translated index, allowing fictitious indices far to the left. -/
theorem outer_index (i : ℤ) (vp : 0 < |M.offset i|) :
    let v := |M.offset i|
    bandProfile v ≤ M.mass i + outerConstant/(M.x*(1+v)^2) + 8*(M.mesh/v)^2 := by
  by_cases near : |M.offset i|≤M.x/8
  · lift i to ℕ using M.near_index near with n
    let y := spinSite M.d (n+1)
    let u := |y-M.x|
    let v := |M.offset n|
    let δ := (spinSite M.d (n+2)-y)/4
    have g := M.near_geometry n near
    have a : u≤4*v := by linarith only [g.1]
    have b : v≤2*u := g.2.1
    have up : 0<u := by linarith only [vp,b]
    have vpos : 0<v := vp
    have sp : M.x-y≠0 := by intro e; have q : y=M.x := (sub_eq_zero.mp e).symm; simp [u,q] at up
    have ca := g.2.2.2.2.2
    have D := detuning_log_cost (δ:=δ) sp ca
    have tm := translated_zero_profile sp
    rw [abs_sub_comm] at tm
    change -log (translatedFactor (M.x-y) 0)=bandProfile u at tm
    have L := site_pair_le_translated M.x y δ ca
    change detunedPair M.d M.x n≤_ at L
    have logL := log_le_log (detuned_pair_bounds M.charge M.x n).1 L
    have absdiv : |δ/(M.x-y)|=δ/u := by rw [abs_div,abs_of_pos g.2.2.2.1,abs_sub_comm]
    have du : δ/u≤2*M.mesh/v := by
      rw [div_le_div_iff₀ up vpos]
      have := mul_le_mul g.2.2.2.2.1 b vpos.le M.mesh_pos.le
      change δ*v≤M.mesh*(2*u) at this
      linarith only [this]
    have dsq := pow_le_pow_left₀ (abs_nonneg (δ/(M.x-y))) (absdiv.le.trans du) 2
    rw [sq_abs] at dsq
    have centerErr : |u-v|≤(spinEdge+u)*u/M.x := by
      have inv := abs_abs_sub_abs_le_abs_sub (y-M.x) (M.offset n)
      rw [abs_sub_comm (y-M.x)] at inv
      exact inv.trans g.2.2.1
    have d := profile_displacement up vpos
    have L0 : 0≤spinEdge+u := add_nonneg edge_nn up.le
    have u4 := mul_le_mul (show spinEdge+u≤spinEdge+4*v by linarith only [a]) a up.le (by linarith only [edge_nn,vpos] : 0≤spinEdge+4*v)
    have scale := div_le_div_of_nonneg_right u4 M.x_pos.le
    have e : spinEdge+4*v≤(spinEdge+4)*(1+v) := by
      nlinarith only [mul_nonneg edge_nn vpos.le]
    have esc := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e
      (show 0≤4*v by positivity)) M.x_pos.le
    have disp := d.trans (mul_le_mul_of_nonneg_left (centerErr.trans (scale.trans esc)) (by positivity))
    have rat : 108/(v*(1+v)^3)*((spinEdge+4)*(1+v)*(4*v)/M.x) =
        (432*(spinEdge+4))/(M.x*(1+v)^2) := by have := M.x_pos; field_simp; ring
    rw [rat] at disp
    have big : 432*(spinEdge+4)/(M.x*(1+v)^2) ≤ outerConstant/(M.x*(1+v)^2) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg M.x_pos.le (sq_nonneg _))
      unfold outerConstant; linarith
    change bandProfile v≤ -log (detunedPair M.d M.x n)+outerConstant/(M.x*(1+v)^2)+8*(M.mesh/v)^2
    change log (translatedFactor (M.x-y) δ)-log (translatedFactor (M.x-y) 0) ≤ _ at D
    have E : (2*M.mesh/v)^2=4*(M.mesh/v)^2 := by ring
    rw [E] at dsq
    linarith only [disp,dsq,D,logL,tm,big]
  · let v := |M.offset i|
    have V : M.x/8<v := lt_of_not_ge near
    have p : 0<v := vp
    have A := profile_tail vp
    have C : 108/(v*(1+v)^2) ≤ outerConstant/(M.x*(1+v)^2) := by
      have xp := M.x_pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have B : 864≤outerConstant := by dsimp [outerConstant]; linarith only [edge_nn]
      have T := mul_le_mul_of_nonneg_right B p.le
      have S := mul_le_mul_of_nonneg_right (show 108*M.x≤outerConstant*v by linarith only [V,T]) (sq_nonneg (1+v))
      linarith only [S]
    change bandProfile v≤_
    linarith only [A,C,M.mass_nonneg i,sq_nonneg (M.mesh/v)]

end EnvelopeMesh
end ModularTwelve
