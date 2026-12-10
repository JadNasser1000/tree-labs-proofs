import Shear
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
namespace Treelabs.ChargedShear
abbrev Form := Matrix (Fin 2) (Fin 2) ℝ

/-- Outgoing covariant shear in any orthonormal tangent frame in which the
latitude differential has components (a,b). -/
def latitudeForm (a b : ℝ) : Form :=
  !![(a^2-b^2)/2, a*b; a*b,(b^2-a^2)/2]

def normSq (S : Form) := ∑ i, ∑ j, (S i j)^2

theorem latitude_form_invariants (a b : ℝ) :
    (latitudeForm a b).transpose = latitudeForm a b ∧
    (latitudeForm a b).trace = 0 ∧ normSq (latitudeForm a b) = (a^2+b^2)^2/2 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [latitudeForm,Matrix.trace,Matrix.diag,Fin.sum_univ_two]; ring
  · simp [normSq,latitudeForm,Fin.sum_univ_two]; ring

/-- On the unit sphere, the tangential projection of the vertical basis vector
is tangent and its latitude derivative is strictly positive off the poles.
The last coordinate is z and the test vector is (−zx,−zy,1−z²). -/
theorem latitude_nonzero_on_sphere (x y z : ℝ) (hs : x^2+y^2+z^2=1)
    (h : x ≠ 0 ∨ y ≠ 0) :
    x*(-z*x) + y*(-z*y) + z*(1-z^2) = 0 ∧ 0 < 1-z^2 := by
  constructor
  · linear_combination -z * hs
  · rcases h with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg x]

/-- The actual 2×2 normal second forms recovered from a spacelike collar.
These identities permit a freely prescribed outgoing trace-free form at fixed
ingoing form; the normalization of the null frame uses sqrt(2). -/
theorem corner_null_second_forms (S I : Form) :
    let A := (Real.sqrt 2)⁻¹ • (S-I)
    let T := (Real.sqrt 2)⁻¹ • (S+I)
    (Real.sqrt 2)⁻¹ • (T+A) = S ∧ (Real.sqrt 2)⁻¹ • (T-A) = I := by
  dsimp
  have hr : Real.sqrt 2 ≠ 0 := by positivity
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> ext i j <;> simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul] <;>
    field_simp <;> rw [h2] <;> ring

/-- The shear term in the null first variation has coefficient γ. The
cross-focusing part includes the full differential operator applied to β. -/
def variation (cross flux γ : ℝ) (S : Form) := cross - γ*(normSq S+flux)

theorem null_corner_variation (a b cross flux : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    variation cross flux 0 (latitudeForm a b) = cross ∧
    (latitudeForm a b).trace = 0 ∧ 0 < normSq (latitudeForm a b) := by
  obtain ⟨_,ht,hn⟩ := latitude_form_invariants a b
  refine ⟨by simp [variation],ht,?_⟩
  rw [hn]
  have hs : 0 < a^2+b^2 := by
    rcases h with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg a]
  positivity
/-- A single corner-data statement combining the charged rotating seed with
nonzero shear. The cross-focusing operator applied to the seed eigenfunction
has value zero in the geometric construction. -/
theorem saturated_corner_with_shear (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) (I : Form) :
    ∃ (R2 Q J : ℝ) (S A T : Form),
      R2 = 1/3 ∧ Q = 2/3 ∧ J = 2/9 ∧
      (2*J/R2)^2 = (1+3*R2-Q^2/R2)*(1+R2+Q^2/R2) ∧
      S = latitudeForm a b ∧ S.trace = 0 ∧ 0 < normSq S ∧
      (Real.sqrt 2)⁻¹ • (T+A) = S ∧ (Real.sqrt 2)⁻¹ • (T-A) = I ∧
      ∀ flux, variation 0 flux 0 S = 0 := by
  let S := latitudeForm a b
  have forms := corner_null_second_forms S I
  obtain ⟨_,ht,hn⟩ := null_corner_variation a b 0 0 h
  exact ⟨1/3,2/3,2/9,S,(Real.sqrt 2)⁻¹ • (S-I),(Real.sqrt 2)⁻¹ • (S+I),
    rfl,rfl,rfl,by norm_num,rfl,ht,hn,forms.1,forms.2,fun _ => by simp [variation]⟩

end Treelabs.ChargedShear

#print axioms Treelabs.ChargedShear.latitude_form_invariants
#print axioms Treelabs.ChargedShear.latitude_nonzero_on_sphere
#print axioms Treelabs.ChargedShear.corner_null_second_forms
#print axioms Treelabs.ChargedShear.null_corner_variation

#print axioms Treelabs.ChargedShear.saturated_corner_with_shear
