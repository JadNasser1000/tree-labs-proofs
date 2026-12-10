import AnalyticGerms
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Matrix.Mul

noncomputable section
namespace Treelabs.Curvature
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.EvolutionProgram
open scoped BigOperators
abbrev Index := Fin 4
abbrev Tensor2 := Matrix Index Index A
def coordinate : Index → Event := Fin.cases dt sp
def coordD (a : Index) := d (coordinate a)

theorem d_sum {ι : Type} (v : Event) (s : Finset ι) (f : ι → A) :
    d v (∑ i ∈ s, f i) = ∑ i ∈ s, d v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d_zero]
  | insert i s hi ih => simp [hi,d_add,ih]

def md (a : Index) (M : Tensor2) : Tensor2 := fun i j => coordD a (M i j)
private theorem md_plus (i : Index) (M N : Tensor2) : md i (M+N) = md i M+md i N := by
  apply Matrix.ext; intro a b; exact d_add _ _ _
private theorem md_minus (i : Index) (M N : Tensor2) : md i (M-N) = md i M-md i N := by
  apply Matrix.ext; intro a b; exact d_sub _ _ _
private theorem md_times (i : Index) (M N : Tensor2) : md i (M*N) = md i M*N+M*md i N := by
  apply Matrix.ext; intro a b; simp only [md,coordD,Matrix.mul_apply,Matrix.add_apply,d_sum,d_mul,Finset.sum_add_distrib]
private theorem md_comm (a b : Index) (M : Tensor2) : md a (md b M) = md b (md a M) := by
  apply Matrix.ext; intro i j; exact commute _ _ _

def bracket (M N : Tensor2) := M*N-N*M
/-- The curvature of a connection, computed from the coordinate derivatives
of its matrices. The first pair of indices is the pair of coordinate directions. -/
def riemann (Γ : Index → Tensor2) (a b : Index) :=
  md a (Γ b) - md b (Γ a) + bracket (Γ a) (Γ b)
def exteriorTerm (Γ : Index → Tensor2) (a b c : Index) :=
  md a (riemann Γ b c) + bracket (Γ a) (riemann Γ b c)

theorem antisymmetric (Γ : Index → Tensor2) (a b : Index) :
    riemann Γ a b = -riemann Γ b a := by unfold riemann bracket; abel

/-- The differential Bianchi identity in exterior-covariant form, for
arbitrary analytic connection coefficients in four coordinates. Each d is
the actual directional derivative on germs of functions near the seed. -/
theorem second_bianchi (Γ : Index → Tensor2) (a b c : Index) :
    exteriorTerm Γ a b c + exteriorTerm Γ b c a + exteriorTerm Γ c a b = 0 := by
  simp only [exteriorTerm,riemann,bracket,md_plus,md_minus,md_times]
  rw [md_comm a b (Γ c),md_comm a c (Γ b),md_comm b c (Γ a)]
  noncomm_ring

def half := scalar (1/2)
def lower (g : Tensor2) (a j k : Index) :=
  half * (coordD j (g a k) + coordD k (g a j) - coordD a (g j k))
/-- Levi-Civita connection from a covariant metric and its inverse in a
coordinate frame. -/
def connection (g inv : Tensor2) (j : Index) : Tensor2 :=
  fun i k => ∑ a, inv i a * lower g a j k

/-- In covariant components the two additional connection terms in the
cyclic sum cancel by torsion freeness. -/
def covTerm (Γ : Index → Tensor2) (a b c : Index) : Tensor2 :=
  exteriorTerm Γ a b c -
    (Matrix.of fun i j => ∑ k, (Γ a k b * riemann Γ k c i j + Γ a k c * riemann Γ b k i j))
theorem covariant_bianchi (Γ : Index → Tensor2) (h : ∀ a b k, Γ a k b = Γ b k a) (a b c : Index) :
    covTerm Γ a b c + covTerm Γ b c a + covTerm Γ c a b = 0 := by
  have hb := second_bianchi Γ a b c
  apply Matrix.ext; intro i j
  have hn := congrArg (fun M : Tensor2 => M i j) hb
  change exteriorTerm Γ a b c i j + exteriorTerm Γ b c a i j + exteriorTerm Γ c a b i j = 0 at hn
  simp only [covTerm,Matrix.add_apply,Matrix.sub_apply,Matrix.zero_apply,Matrix.of_apply]
  have cancel : (∑ k, (Γ a k b * riemann Γ k c i j + Γ a k c * riemann Γ b k i j)) +
      (∑ k, (Γ b k c * riemann Γ k a i j + Γ b k a * riemann Γ c k i j)) +
      (∑ k, (Γ c k a * riemann Γ k b i j + Γ c k b * riemann Γ a k i j)) = 0 := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    have anti (u : Index) : riemann Γ k u i j = -riemann Γ u k i j :=
      congrArg (fun M : Tensor2 => M i j) (antisymmetric Γ k u)
    rw [anti a,anti b,anti c,h b a k,h c a k,h c b k]; ring
  linear_combination hn - cancel

theorem metric_bianchi (g inv : Tensor2) (sym : ∀ i j, g i j = g j i) (a b c : Index) :
    let Γ := connection g inv
    covTerm Γ a b c + covTerm Γ b c a + covTerm Γ c a b = 0 := by
  apply covariant_bianchi
  intro i j k
  unfold connection
  apply Finset.sum_congr rfl
  intro l _; simp only [lower,sym i j]; ring
end Treelabs.Curvature
