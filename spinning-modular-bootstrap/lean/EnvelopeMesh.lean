import SiteEnvelopeEstimates
import PairMassGrid

namespace ModularTwelve
open Real Set

/-- A fixed charge and an observation point in the asymptotic region. -/
structure EnvelopeMesh where
  d : ℝ
  x : ℝ
  charge : 39≤d
  large : 8≤x
  edge : 8*spinEdge≤x

namespace EnvelopeMesh
variable (M : EnvelopeMesh)
noncomputable def density := 2*M.d/3
noncomputable def mesh := 1/(M.density*M.x)
noncomputable def center := M.d*spinCount M.x-11/4
noncomputable def offset (i : ℤ) := M.mesh*((i:ℝ)-M.center)
noncomputable def mass : ℤ → ℝ
  | .ofNat n => -log (detunedPair M.d M.x n)
  | .negSucc _ => 0

theorem d_pos : 0<M.d := by linarith only [M.charge]
theorem x_pos : 0<M.x := by linarith only [M.large]
theorem density_pos : 0<M.density := by unfold density; have := M.d_pos; positivity
theorem mesh_pos : 0<M.mesh := one_div_pos.mpr (mul_pos M.density_pos M.x_pos)
theorem mesh_le_one : M.mesh≤1 := by
  unfold mesh
  rw [div_le_one (mul_pos M.density_pos M.x_pos)]
  have K : 1≤M.density := by unfold density; linarith only [M.charge]
  nlinarith only [mul_nonneg (sub_nonneg.mpr K) M.x_pos.le,M.large]

theorem mass_nonneg (i : ℤ) : 0≤M.mass i := by
  cases i with
  | negSucc n => exact le_rfl
  | ofNat n => exact neg_nonneg.mpr (log_nonpos (detuned_pair_bounds M.charge M.x n).1.le
      (detuned_pair_bounds M.charge M.x n).2.1)

theorem actual_offset (n : ℕ) : M.offset n=countOffset M.x (spinSite M.d (n+1)) := by
  unfold offset center mesh density countOffset
  rw [(spin_site_spec M.d_pos _).2]
  push_cast
  have := M.d_pos
  have := M.x_pos
  field_simp
  ring

private theorem count_mono {u v : ℝ} (hu : spinEdge≤u) (uv : u≤v) :
    spinCount u≤spinCount v := by
  linarith only [(spin_count_increment hu uv).1,sq_nonneg (v-u)]

/-- Every virtual index in the near window is a genuine positive pair. -/
theorem near_index {i : ℤ} (near : |M.offset i|≤M.x/8) : 0 ≤ i := by
  have xp := M.x_pos
  have dp := M.d_pos
  have E : spinEdge≤M.x := by linarith only [M.edge,xp]
  have B := (spin_count_increment (le_refl spinEdge) E).1
  rw [show spinCount spinEdge=0 by simp [spinCount],sub_zero] at B
  have G := mul_le_mul_of_nonneg_left B dp.le
  have N := (abs_le.mp near).1
  unfold offset mesh at N
  rw [one_div_mul_eq_div,le_div_iff₀ (mul_pos M.density_pos xp)] at N
  unfold center density at N
  have S' : (3*M.x/4)^2≤(M.x-spinEdge)^2 :=
    pow_le_pow_left₀ (by linarith only [xp]) (by linarith only [M.edge,xp]) 2
  have D := mul_le_mul_of_nonneg_left S' dp.le
  have X : 64≤M.x^2 := by nlinarith only [sq_nonneg (M.x-8),M.large]
  have U := mul_le_mul_of_nonneg_left X (show 0≤M.d by linarith only [dp])
  have : (0:ℝ) ≤ i := by nlinarith only [G,N,D,U,M.charge]
  exact_mod_cast this

theorem near_site (n : ℕ) (near : |M.offset n|≤M.x/8) :
    M.x/2≤spinSite M.d (n+1) ∧ spinSite M.d (n+1)≤3*M.x/2 := by
  let y := spinSite M.d (n+1)
  have xp := M.x_pos
  have e := M.edge
  have ey : spinEdge≤y := (spin_site_spec M.d_pos _).1.le
  rw [M.actual_offset] at near
  change |((3/2)*(spinCount y-spinCount M.x))/M.x|≤M.x/8 at near
  rw [abs_div,abs_of_pos xp,div_le_iff₀ xp] at near
  have N := abs_le.mp near
  constructor
  · by_contra! small
    have P := count_mono ey small.le
    have L := (site_interval_density (show spinEdge≤M.x/2 by linarith)
      (show M.x/2≤M.x by linarith)).1
    have V := mul_le_mul_of_nonneg_right e xp.le
    dsimp only [y] at P N
    nlinarith only [P,L,N.1,V,sq_pos_of_pos xp]
  · by_contra! big
    have P := count_mono (show spinEdge≤3*M.x/2 by linarith)
      big.le
    have L := (site_interval_density (show spinEdge≤M.x by linarith)
      (show M.x≤3*M.x/2 by linarith)).1
    have V := mul_le_mul_of_nonneg_right e xp.le
    dsimp only [y] at P N
    nlinarith only [P,L,N.2,V,sq_pos_of_pos xp]

theorem near_geometry (n : ℕ) (near : |M.offset n|≤M.x/8) :
    let y := spinSite M.d (n+1)
    let s := y-M.x
    let δ := (spinSite M.d (n+2)-y)/4
    |s|/4≤|M.offset n| ∧ |M.offset n|≤2*|s| ∧
    |M.offset n-s|≤(spinEdge+|s|)*|s|/M.x ∧ 0<δ ∧ δ≤M.mesh ∧ 0≤cos (π*δ) := by
  have Y := M.near_site n near
  have C := local_count_comparison M.x_pos M.edge Y.1 Y.2
  rw [←M.actual_offset] at C
  have sp := spin_site_spacing M.d_pos (n+1)
  have D := local_site_detuning M.d_pos M.x_pos (show 4*spinEdge≤M.x by linarith only [M.edge,M.x_pos]) (n+1) Y.1
  have e : √(3/M.d)≤1 := sqrt_le_one.mpr ((div_le_one M.d_pos).2 (by linarith only [M.charge]))
  dsimp only
  refine ⟨C.1,C.2.1,C.2.2,by linarith only [sp.1],D,?_⟩
  apply cos_nonneg_of_mem_Icc
  constructor
  · nlinarith only [mul_pos pi_pos sp.1,pi_pos]
  · nlinarith only [mul_le_mul_of_nonneg_left (sp.2.trans e) pi_pos.le,pi_pos]

end EnvelopeMesh
end ModularTwelve
