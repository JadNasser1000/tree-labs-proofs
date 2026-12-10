module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section

/-! De Bièvre, Langrenez and Radchenko, §7.2, Eq. (7.5), at λ = 1/20.
The group and its dual are ordered 00, 01, 10, 11. -/
namespace Spriet.Converse.Klein
open scoped BigOperators ComplexConjugate ComplexOrder
open Matrix
abbrev I := Fin 4
abbrev Mat := Matrix I I ℂ

def H : Matrix I I ℤ := !![1,1,1,1; 1,-1,1,-1; 1,1,-1,-1; 1,-1,-1,1]
def R : Matrix I I ℤ := !![194,-111,-111,32; -111,986,0,111; -111,0,226,111; 32,111,111,194]
def W : Matrix I I ℤ := !![1,-4,-4,8; -4,9,0,4; -4,0,9,4; 8,4,4,1]
/-- Dual symbol for the observable 20 V★. -/
def D : Matrix I I ℤ := fun i k => H i k * ∑ j, W i j * H j k
noncomputable def rho : Mat := fun i j => (R i j : ℂ) / 1600
noncomputable def kd (A : Mat) (i k : I) : ℂ :=
  (H i k : ℂ) * (∑ j, A i j * (H j k : ℂ)) / 4
noncomputable def score (A : Mat) : ℝ := ∑ i, ∑ k, (D i k : ℝ) * (kd A i k).re
def KDPositive (A : Mat) : Prop := ∀ i k, 0 ≤ (kd A i k).re ∧ (kd A i k).im = 0
noncomputable def proj (v : I → ℂ) : Mat := fun i j => v i * conj (v j)
noncomputable def fourier (v : I → ℂ) (k : I) : ℂ := (∑ j, (H j k : ℂ) * v j) / 2
def Pure : Set Mat := {A | ∃ v : I → ℂ, ∑ i, ‖v i‖^2 = 1 ∧ A = proj v ∧ KDPositive A}

private theorem hsign (i k : I) : H i k = 1 ∨ H i k = -1 := by
  fin_cases i <;> fin_cases k <;> decide

set_option maxRecDepth 8000 in
theorem rectangles : ∀ S T : Finset I, S.card * T.card = 4 →
    ∑ i ∈ S, ∑ k ∈ T, D i k ≤ 36 := by decide

private noncomputable def gramCols : Mat :=
  !![1,1,-111/986,-111/226; 0,0,1,0; 0,0,0,1; 1,-1,111/986,111/226]
private noncomputable def piv : I → ℂ := ![113/1600,779166/(55709*1600),986/1600,226/1600]

theorem rho_psd : rho.PosSemidef := by
  have h : (diagonal piv).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [piv, Complex.le_def]
  have eqn : rho = gramCols * diagonal piv * gramColsᴴ := by
    ext i j : 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [rho,R,gramCols,piv,Fin.sum_univ_four,map_ofNat,Complex.star_def,Complex.ext_iff]
  rw [eqn]
  exact h.mul_mul_conjTranspose_same gramCols

theorem rho_trace : rho.trace = 1 := by
  norm_num [Matrix.trace, Matrix.diag, rho, R, Fin.sum_univ_four, Complex.ext_iff]

theorem rho_kd : KDPositive rho := by
  intro i k
  fin_cases i <;> fin_cases k <;>
    norm_num [kd,rho,H,R,Fin.sum_univ_four,Complex.add_re,Complex.mul_re,Complex.mul_im]

theorem rho_score : score rho = 48 / 5 := by
  norm_num [score,kd,rho,D,R,W,H,Fin.sum_univ_four,Complex.add_re,Complex.mul_re]

private theorem kd_proj (v : I → ℂ) (i k : I) :
    kd (proj v) i k = (H i k : ℂ) * v i * conj (fourier v k) / 2 := by
  simp [kd,proj,fourier,Fin.sum_univ_four,map_div₀,map_ofNat,map_add,map_mul]
  ring

theorem rows (v : I → ℂ) (i : I) : ∑ k, (kd (proj v) i k).re = ‖v i‖^2 := by
  rw [← Complex.re_sum,Complex.sq_norm]
  have e : (∑ k, kd (proj v) i k) = v i * conj (v i) := by
    fin_cases i <;> norm_num [kd,proj,H,Fin.sum_univ_four] <;> ring
  rw [e,Complex.mul_conj,Complex.ofReal_re]

theorem cols (v : I → ℂ) (k : I) : ∑ i, (kd (proj v) i k).re = ‖fourier v k‖^2 := by
  rw [← Complex.re_sum,Complex.sq_norm]
  have e : (∑ i, kd (proj v) i k) = fourier v k * conj (fourier v k) := by
    simp only [kd_proj]
    simp [fourier,Fin.sum_univ_four]
    ring
  rw [e,Complex.mul_conj,Complex.ofReal_re]

theorem abs_entry (v : I → ℂ) (hp : KDPositive (proj v)) (i k : I) :
    2 * (kd (proj v) i k).re = ‖v i‖ * ‖fourier v k‖ := by
  obtain ⟨hr, hi⟩ := hp i k
  have eqn : ((kd (proj v) i k).re : ℂ) = kd (proj v) i k := Complex.ext rfl (by simpa using hi.symm)
  have hn : ‖kd (proj v) i k‖ = (kd (proj v) i k).re := eqn ▸ Complex.norm_of_nonneg hr
  calc
    _ = 2 * ‖kd (proj v) i k‖ := by rw [hn]
    _ = _ := by
      rw [kd_proj]
      rcases hsign i k with h | h <;>
        norm_num [h,norm_mul,norm_div,Complex.norm_conj] <;> ring


end Spriet.Converse.Klein
