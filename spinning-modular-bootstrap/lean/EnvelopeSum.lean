import EnvelopeCentral
import EnvelopeOuter

namespace ModularTwelve
open Real Set Filter
open scoped Topology BigOperators
namespace EnvelopeMesh
variable (M : EnvelopeMesh)

noncomputable def leftIndex (j : ℕ) : ℤ := ⌊M.center⌋-j
noncomputable def rightIndex (j : ℕ) : ℤ := (j:ℤ)+(⌊M.center⌋+1)
noncomputable def pairedMass (j : ℕ) := M.mass (M.rightIndex j)+M.mass (M.leftIndex j)
noncomputable def midpointMass (j : ℕ) := 2*bandProfile (((j:ℝ)+1/2)*M.mesh)

theorem actual_mass_sum : HasSum M.pairedMass (-log (∏' n,detunedPair M.d M.x n)) := by
  have A := detuned_log_sum M.charge M.x
  have I : HasSum M.mass (-log (∏' n,detunedPair M.d M.x n)) := by
    have H : HasSum (fun n : ℕ => M.mass n) (-log (∏' n,detunedPair M.d M.x n)) := A.1.hasSum_iff.mpr A.2
    have Z : HasSum (fun n : ℕ => M.mass (-(n+1))) 0 := hasSum_zero
    simpa using H.of_nat_of_neg_add_one Z
  have H := ((Equiv.addRight (⌊M.center⌋+1)).hasSum_iff.mpr I).nat_add_neg_add_one
  apply H.congr_fun
  intro n
  change M.mass _ + M.mass (⌊M.center⌋-n)=M.mass _+M.mass (-(n+1)+(⌊M.center⌋+1))
  rw [show -(n+1)+(⌊M.center⌋+1)=⌊M.center⌋-n by ring]
  rfl

private theorem positions (j : ℕ) :
    |M.offset (M.leftIndex j)|=((j:ℝ)+Int.fract M.center)*M.mesh ∧
    |M.offset (M.rightIndex j)|=((j:ℝ)+1-Int.fract M.center)*M.mesh := by
  have h0 := Int.fract_nonneg M.center
  have h1 := Int.fract_lt_one M.center
  have J : (0:ℝ)≤j := by positivity
  have mp := M.mesh_pos
  dsimp only [offset,leftIndex,rightIndex]
  push_cast
  rw [←Int.self_sub_fract M.center]
  constructor
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos mp.le (by linarith only [h0,J]))]
    ring
  · rw [abs_of_nonneg (mul_nonneg mp.le (by linarith only [h1,J]))]
    ring

private theorem first_pair : M.midpointMass 0≤M.pairedMass 0+2*centralLoss := by
  have P := M.positions 0
  have A : |M.offset (M.leftIndex 0)|≤M.mesh := by
    rw [P.1]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_right (Int.fract_lt_one M.center).le M.mesh_pos.le]
  have B : |M.offset (M.rightIndex 0)|≤M.mesh := by
    rw [P.2]; push_cast
    nlinarith only [mul_nonneg (Int.fract_nonneg M.center) M.mesh_pos.le]
  change 2*bandProfile (((0:ℕ):ℝ)+1/2 |> (· * M.mesh))≤_
  simp only [Nat.cast_zero,zero_add,one_div,mul_comm (2:ℝ)⁻¹,←div_eq_mul_inv]
  dsimp only [pairedMass]
  linarith only [M.central_index _ A,M.central_index _ B]

/-- Budget for the still unsummed pairs. Its successive differences bound
both the displacement error and the detuning error. -/
noncomputable def remainingLoss (n : ℕ) :=
  2*(outerConstant*M.density/(1+(n:ℝ)*M.mesh)+16/((n:ℝ)+1))

private theorem one_outer {n : ℕ} {i : ℤ}
    (lower : ((n:ℝ)+1)*M.mesh≤|M.offset i|) :
    bandProfile |M.offset i| ≤ M.mass i+(M.remainingLoss n-M.remainingLoss (n+1))/2 := by
  let h := M.mesh
  let v := |M.offset i|
  let a := 1+(n:ℝ)*h
  let b := 1+((n:ℝ)+1)*h
  let j := (n:ℝ)+1
  have hp : 0<h := M.mesh_pos
  have jp : 0<j := by dsimp [j]; positivity
  have vp : 0<v := (mul_pos jp hp).trans_le lower
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have bv : b≤1+v := by dsimp only [b]; linarith only [lower]
  have D := M.outer_index i vp
  have invx : 1/M.x=M.density*h := by
    dsimp only [h,mesh]; have := M.x_pos; have := M.density_pos; field_simp
  have first : outerConstant/(M.x*(1+v)^2)≤outerConstant*M.density*(1/a-1/b) := by
    have form : outerConstant/(M.x*(1+v)^2)=outerConstant*M.density*(h/(1+v)^2) := by
      rw [show outerConstant/(M.x*(1+v)^2)=outerConstant*(1/M.x)/(1+v)^2 by rw [div_mul_eq_div_div]; ring,invx]; ring
    rw [form]
    apply mul_le_mul_of_nonneg_left _ (mul_pos outerConstant_pos M.density_pos).le
    apply (div_le_div_of_nonneg_left hp.le (sq_pos_of_pos bp) (pow_le_pow_left₀ bp.le bv 2)).trans
    rw [div_sub_div _ _ ap.ne' bp.ne',one_mul,mul_one,show b-a=h by dsimp [a,b]; ring]
    apply div_le_div_of_nonneg_left hp.le (mul_pos ap bp)
    have ab : a≤b := by dsimp [a,b]; linarith only [hp]
    simpa [sq] using mul_le_mul_of_nonneg_right ab bp.le
  have two : 8*(h/v)^2≤16*(1/j-1/(j+1)) := by
    have H : h/v≤1/j := (div_le_div_iff₀ vp jp).mpr (by linarith only [lower])
    have K := pow_le_pow_left₀ (div_pos hp vp).le H 2
    have jp1 : 0<j+1 := by positivity
    have J : (1/j)^2 ≤ 2*(1/j-1/(j+1)) := by
      rw [div_sub_div _ _ jp.ne' jp1.ne']
      field_simp
      dsimp only [j]; nlinarith only [show (0:ℝ)≤n by positivity]
    linarith only [K,J]
  change bandProfile v≤M.mass i+outerConstant/(M.x*(1+v)^2)+8*(h/v)^2 at D
  change bandProfile v≤M.mass i+_
  unfold remainingLoss
  push_cast
  dsimp only [a,b,j,h,v] at first two
  dsimp only [h,v] at D ⊢
  exact (D.trans (add_le_add (add_le_add_right first (M.mass i)) two)).trans_eq (by ring)

private theorem outer_pair (n : ℕ) :
    M.midpointMass (n+1)≤M.pairedMass (n+1)+M.remainingLoss n-M.remainingLoss (n+1) := by
  let j := n+1
  let u := |M.offset (M.leftIndex j)|
  let v := |M.offset (M.rightIndex j)|
  have P := M.positions j
  have ul : ((n:ℝ)+1)*M.mesh≤u := by
    dsimp only [u]; rw [P.1]; dsimp [j]; push_cast
    nlinarith only [mul_nonneg (Int.fract_nonneg M.center) M.mesh_pos.le]
  have vl : ((n:ℝ)+1)*M.mesh≤v := by
    dsimp only [v]; rw [P.2]; dsimp [j]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_right (Int.fract_lt_one M.center).le M.mesh_pos.le]
  have p := mul_pos (show 0<(n:ℝ)+1 by positivity) M.mesh_pos
  have C := profile_midpoint (p.trans_le ul) (p.trans_le vl)
  have eq : (u+v)/2=((j:ℝ)+1/2)*M.mesh := by dsimp only [u,v]; rw [P.1,P.2]; ring
  rw [eq] at C
  have A := M.one_outer ul
  have B := M.one_outer vl
  change bandProfile u≤_ at A
  change bandProfile v≤_ at B
  change M.midpointMass j≤M.pairedMass j+M.remainingLoss n-M.remainingLoss j
  dsimp only [midpointMass,pairedMass]
  linarith only [C,A,B]

/-- The actual detuned product realizes the full midpoint coefficient with a
constant explicit in the charge and independent of the observation phase. -/
theorem mesh_log_bound : π/M.mesh-8 ≤ -log (∏' n,detunedPair M.d M.x n)+2*centralLoss+
    (2*(outerConstant*M.density+16)) := by
  have eq (j : ℕ) : M.midpointMass j=2*(-log (limitingSitePair (((j:ℝ)+1/2)*M.mesh))) := by
    unfold midpointMass; rw [profile_log_pair (mul_pos (by positivity) M.mesh_pos)]
  have mid := midpoint_log_mass M.mesh_pos
  have H : HasSum M.midpointMass (2*∑' j : ℕ,-log (limitingSitePair (((j:ℝ)+1/2)*M.mesh))) :=
    (mid.1.hasSum.mul_left 2).congr_fun eq
  let K := 2*centralLoss+M.remainingLoss 0
  have finite (N : ℕ) :
      ∑ j ∈ Finset.range (N+1), M.midpointMass j ≤
        (∑ j ∈ Finset.range (N+1), M.pairedMass j)+K-M.remainingLoss N := by
    induction N with
    | zero => simp [K]; linarith only [M.first_pair]
    | succ N ih =>
      rw [Finset.sum_range_succ (n:=N+1),Finset.sum_range_succ (n:=N+1)]
      linarith only [ih,M.outer_pair N]
  have upper : ∀ᶠ N : ℕ in atTop, (∑ j ∈ Finset.range N, M.midpointMass j)≤
      (∑ j ∈ Finset.range N, M.pairedMass j)+K := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N nz
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
    have nn : 0≤M.remainingLoss n := by
      dsimp only [remainingLoss]; have := M.mesh_pos; have := M.density_pos; have := outerConstant_pos; positivity
    linarith only [finite n,nn]
  have U := le_of_tendsto_of_tendsto H.tendsto_sum_nat (M.actual_mass_sum.tendsto_sum_nat.add_const K) upper
  have R : M.remainingLoss 0=2*(outerConstant*M.density+16) := by simp [remainingLoss]
  dsimp only [K] at U
  rw [R] at U
  linarith only [mid.2,U]

end EnvelopeMesh
end ModularTwelve
