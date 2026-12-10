import TimeChart
import EvolutionProgram
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
namespace Treelabs.TimeEvolution
open TimeChart EvolutionProgram Metric
open Treelabs.Nagumo (weight weight_pos weight_convolution weight_step)
set_option maxHeartbeats 2400000
abbrev Ext := Series → Nat → Field
abbrev Coefficients := Nat → Slot → Field

def order : Expr → Nat
  | .known _ | .var _ => 0
  | .neg a => order a
  | .add a b => max (order a) (order b)
  | .mul a b => order a + order b
  | .dx _ a => order a + 1

def cost (M : ℝ) : Expr → ℝ
  | .known _ | .var _ => M
  | .neg a => cost M a
  | .add a b => cost M a + cost M b
  | .mul a b => 8*cost M a*cost M b
  | .dx _ a => (2*Real.exp 1)*cost M a

def eval (ext : Ext) (U : Coefficients) : Expr → Nat → Field
  | .known f,n => ext f n
  | .var i,n => U n i
  | .neg a,n => -(eval ext U a n)
  | .add a b,n => eval ext U a n + eval ext U b n
  | .mul a b,n => fun z => ∑ k ∈ Finset.range (n+1), eval ext U a k z * eval ext U b (n-k) z
  | .dx i a,n => D i (eval ext U a n)

def scale (L : ℝ) (n o : Nat) := L^n * weight n * ((n:ℝ)+1)^o

def Control (R L M : ℝ) (n o : Nat) (f : Field) :=
  Hol R f ∧ Bound R (n+o) (M*scale L n o) f

def Inputs (ext : Ext) (R L M : ℝ) : Expr → Prop
  | .known f => ∀ n, Control R L M n 0 (ext f n)
  | .var _ => True
  | .neg a | .dx _ a => Inputs ext R L M a
  | .add a b | .mul a b => Inputs ext R L M a ∧ Inputs ext R L M b

theorem cost_nonneg (M : ℝ) (hM : 0 ≤ M) (P : Expr) : 0 ≤ cost M P := by
  induction P <;> simp only [cost] <;> positivity

private theorem scale_nonneg {L : ℝ} (hL : 0 ≤ L) (n o : Nat) : 0 ≤ scale L n o := by
  unfold scale
  have := weight_pos n
  positivity

theorem promote {R L M : ℝ} {n a b : Nat} {f : Field}
    (hR : R ≤ 1) (hL : 0 ≤ L) (hM : 0 ≤ M) (hab : a ≤ b)
    (h : Control R L M n a f) : Control R L M n b f := by
  refine ⟨h.1,?_⟩
  intro z hz
  have hδ : 0 ≤ TimeChart.delta R z := sub_nonneg.mpr hz.le
  have hδ' : TimeChart.delta R z ≤ 1 := by unfold TimeChart.delta; linarith [norm_nonneg z]
  have hp := pow_le_pow_of_le_one hδ hδ' (Nat.add_le_add_left hab n)
  have hsc : scale L n a ≤ scale L n b := by
    unfold scale
    apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1) hab)
    exact mul_nonneg (pow_nonneg hL _) (weight_pos _).le
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
    ((h.2 z hz).trans (mul_le_mul_of_nonneg_left hsc hM))

private theorem product_control {R L A B : ℝ} {n a b : Nat} {f g : Nat → Field}
    (hL : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ k ≤ n, Control R L A k a (f k)) (hg : ∀ k ≤ n, Control R L B k b (g k)) :
    Control R L (8*A*B) n (a+b) (fun z => ∑ k ∈ Finset.range (n+1), f k z * g (n-k) z) := by
  constructor
  · intro z hz
    apply Finset.analyticAt_fun_sum
    intro k hk
    exact ((hf k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).1 z hz).mul
      ((hg _ (Nat.sub_le _ _)).1 z hz)
  intro z hz
  have hδ : 0 ≤ TimeChart.delta R z := sub_nonneg.mpr hz.le
  let C := A*B*L^n*((n:ℝ)+1)^(a+b)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have one (k : Nat) (hk : k ≤ n) :
      ‖f k z * g (n-k) z‖ * TimeChart.delta R z ^ (n+(a+b)) ≤ C*(weight k*weight (n-k)) := by
    have e : k + (n-k) = n := Nat.add_sub_of_le hk
    have expEq : (k+a)+(n-k+b) = n+(a+b) := by omega
    have h₁ := (hf k hk).2 z hz
    have h₂ := (hg (n-k) (Nat.sub_le n k)).2 z hz
    have h₃ := mul_le_mul h₁ h₂ (mul_nonneg (norm_nonneg _) (pow_nonneg hδ _))
      (mul_nonneg ha (scale_nonneg hL _ _))
    have hka : ((k:ℝ)+1)^a ≤ ((n:ℝ)+1)^a := by gcongr
    have hkb : (((n-k:Nat):ℝ)+1)^b ≤ ((n:ℝ)+1)^b := by
      gcongr; exact_mod_cast Nat.sub_le n k
    rw [norm_mul,← expEq,pow_add]
    calc
      _ = (‖f k z‖*TimeChart.delta R z^(k+a))*(‖g (n-k) z‖*TimeChart.delta R z^(n-k+b)) := by ring
      _ ≤ (A*scale L k a)*(B*scale L (n-k) b) := h₃
      _ ≤ (A*(L^k*weight k*((n:ℝ)+1)^a))*
          (B*(L^(n-k)*weight (n-k)*((n:ℝ)+1)^b)) := by
        unfold scale
        have ht := weight_pos k
        have hs := weight_pos (n-k)
        gcongr
      _ = C * (weight k * weight (n-k)) := by
        dsimp [C]
        rw [← e] at ⊢
        simp only [Nat.add_sub_cancel_left]
        rw [pow_add L,pow_add ((↑(k+(n-k)):ℝ)+1)]
        ring
  calc
    _ ≤ (∑ k ∈ Finset.range (n+1), ‖f k z * g (n-k) z‖)*TimeChart.delta R z^(n+(a+b)) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hδ _)
    _ ≤ ∑ k ∈ Finset.range (n+1), C*(weight k*weight (n-k)) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum (fun k hk => one k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ ≤ C*(8*weight n) := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (weight_convolution n) hC
    _ = _ := by unfold C scale; ring

theorem expression_majorant (ext : Ext) (U : Coefficients) (R L M : ℝ)
    (hR : R ≤ 1) (hL : 0 ≤ L) (hM : 0 ≤ M) (P : Expr) (n : Nat)
    (ho : order P ≤ 1) (hp : Inputs ext R L M P)
    (hU : ∀ k ≤ n, ∀ i, Control R L M k 0 (U k i)) :
    Control R L (cost M P) n (order P) (eval ext U P n) := by
  induction P generalizing n with
  | known f => exact hp n
  | var s => exact hU n le_rfl s
  | neg a ih =>
    obtain ⟨h,b⟩ := ih n ho hp hU
    exact ⟨fun z hz => (h z hz).neg,fun z hz => by simpa [eval,order,cost] using b z hz⟩
  | add a b ia ib =>
    have ha := promote (b := max (order a) (order b)) hR hL (cost_nonneg M hM a) (Nat.le_max_left _ _)
      (ia n ((Nat.le_max_left _ _).trans ho) hp.1 hU)
    have hb := promote hR hL (cost_nonneg M hM b) (Nat.le_max_right _ _) (b := max (order a) (order b))
      (ib n ((Nat.le_max_right _ _).trans ho) hp.2 hU)
    refine ⟨fun z hz => (ha.1 z hz).add (hb.1 z hz),?_⟩
    intro z hz
    have hδ : 0 ≤ TimeChart.delta R z := sub_nonneg.mpr hz.le
    have ht := mul_le_mul_of_nonneg_right (norm_add_le (eval ext U a n z) (eval ext U b n z))
      (pow_nonneg hδ (n + max (order a) (order b)))
    change ‖eval ext U a n z + eval ext U b n z‖ * _ ≤ (cost M a+cost M b)*_
    rw [add_mul] at ht ⊢
    exact ht.trans (add_le_add (ha.2 z hz) (hb.2 z hz))
  | mul a b ia ib =>
    apply product_control hL (cost_nonneg M hM a) (cost_nonneg M hM b)
    · intro k hk
      exact ia k ((Nat.le_add_right _ _).trans ho) hp.1 (fun j hj => hU j (hj.trans hk))
    · intro k hk
      exact ib k ((Nat.le_add_left _ _).trans ho) hp.2 (fun j hj => hU j (hj.trans hk))
  | dx i a ih =>
    have e : order a = 0 := by change order a + 1 ≤ 1 at ho; omega
    have hc := ih n (by omega) hp hU
    rw [e] at hc
    have hb : Bound R n (cost M a*scale L n 0) (eval ext U a n) := by simpa using hc.2
    have der := derivative_bound R _ n i _ hc.1
      (mul_nonneg (cost_nonneg M hM a) (scale_nonneg hL _ _)) hb
    refine ⟨?_,?_⟩
    · intro z hz
      let map := ContinuousLinearMap.apply ℂ ℂ (axis i)
      exact (map.analyticAt _).comp (hc.1 z hz).fderiv
    · intro z hz
      simpa [eval,order,cost,e,scale,mul_assoc,mul_left_comm,mul_comm] using der z hz
end Treelabs.TimeEvolution
