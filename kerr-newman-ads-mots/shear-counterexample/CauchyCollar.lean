import Majorant
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.FinCases

noncomputable section
namespace Treelabs.Cauchy
open Nagumo CollarProgram Metric
set_option maxHeartbeats 3000000

/-- Only the prescribed inputs are bounded here. No solution coefficient is
an input to the theorem. -/
def Raw (ext : Ext) (R K B : ℝ) : Expr → Prop
  | .known f => ∀ n, Hol R (ext f n) ∧ Bound R 0 (K*B^n) (ext f n)
  | .var _ => True
  | .neg a | .dx _ a => Raw ext R K B a
  | .add a b | .mul a b => Raw ext R K B a ∧ Raw ext R K B b

private theorem absorb (n : Nat) : ((n:ℝ)+1)*((n:ℝ)+2) ≤ 2*4^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]

private theorem raw_inputs {ext : Ext} {R K B L M : ℝ} (P : Expr)
    (hr : R ≤ 1) (hk : 0 ≤ K) (hb : 0 ≤ B) (hL : 4*B ≤ L) (hM : 2*K ≤ M)
    (h : Raw ext R K B P) : Inputs ext R L M P := by
  induction P with
  | known f =>
    intro n
    refine ⟨(h n).1,?_⟩
    intro z hz
    have hd : Nagumo.delta R z ≤ 1 := by unfold Nagumo.delta; linarith [norm_nonneg z]
    have hd0 : 0 ≤ Nagumo.delta R z := sub_nonneg.mpr hz.le
    have hδ := pow_le_one₀ (n := n) hd0 hd
    have hval : ‖ext f n z‖ ≤ K*B^n := by simpa using (h n).2 z hz
    have hab : B^n ≤ 2*(4*B)^n*weight n := by
      unfold weight
      rw [mul_pow]
      field_simp
      nlinarith [mul_nonneg (pow_nonneg hb n) (sub_nonneg.mpr (absorb n))]
    simp only [Nat.add_zero,scale,pow_zero,mul_one]
    calc
      _ ≤ ‖ext f n z‖ := mul_le_of_le_one_right (norm_nonneg _) hδ
      _ ≤ K*B^n := hval
      _ ≤ K*(2*(4*B)^n*weight n) := mul_le_mul_of_nonneg_left hab hk
      _ = (2*K)*((4*B)^n*weight n) := by ring
      _ ≤ _ := by
        have hw := weight_pos n
        have hb' : 0 ≤ 4*B := by positivity
        have hm : 0 ≤ M := by linarith
        gcongr
  | var => trivial
  | neg a ih | dx _ a ih => exact ih h
  | add a b ia ib | mul a b ia ib => exact ⟨ia h.1,ib h.2⟩

private theorem oadd (a b : Expr) : order (a+b) = max (order a) (order b) := rfl
private theorem omul (a b : Expr) : order (a*b) = order a + order b := rfl
private theorem osub (a b : Expr) : order (a-b) = max (order a) (order b) := rfl
private theorem oneg (a : Expr) : order (-a) = order a := rfl
private theorem ohalf : order half = 0 := rfl
private theorem onum (c : ℝ) : order (Expr.num c) = 0 := rfl
private theorem odelta (i j : Axis) : order (CollarProgram.delta i j) = 0 := rfl
attribute [local simp] oadd omul osub oneg ohalf onum odelta

theorem collar_first_order (d : Background) (i : Slot) : order (rhs d i) ≤ 1 := by
  have hr (a b) : order (System.raised ops (fields d) a b) = 0 := by simp [System.raised,ops,fields,order]
  have hA (a b) : order (System.mixedA ops (fields d) a b) = 0 := by
    simp [System.mixedA,System.half,System.delta,ops,fields,order]
  have hT (a b) : order (System.mixedT ops (fields d) a b) = 0 := by
    simp [System.mixedT,System.baseT,System.sum2,System.half,System.delta,ops,fields,order,System.raised]
  have hg (k a b) : order (System.gamma ops (fields d) k a b) = 0 := by
    simp [System.gamma,System.sum2,System.delta,ops,fields,order]
  simp only [ops,fields] at hr hA hT hg
  cases i <;> simp [rhs,System.rhs,System.lapHat,System.divW,System.divT,System.wNorm,
    System.pairTrace,System.sum2,hA,hT,hg,hr,System.half,order,ops,fields]

instance : Fintype Slot := Fintype.ofList
  [.u,.h,.tau,.p 0,.p 1,.w 0,.w 1,.e,.b,.z,.v] (by
    intro i; cases i with
    | p i | w i => fin_cases i <;> decide
    | _ => decide)

def formal (ext : Ext) (P : Slot → Expr) (ini : Slot → Field) : Nat → Coefficients
  | 0 => fun _ => ini
  | n+1 => let prev := formal ext P ini n
           fun k => if k=n+1 then fun i z => eval ext prev (P i) n z / ((n:ℂ)+1)
                    else prev k

def series (ext : Ext) (P : Slot → Expr) (ini : Slot → Field) : Coefficients :=
  fun n => formal ext P ini n n

private theorem agree (ext : Ext) (P : Slot → Expr) (ini : Slot → Field) (n k : Nat)
    (hk : k ≤ n) : formal ext P ini n k = series ext P ini k := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; rfl
  | succ n ih =>
    by_cases e : k=n+1
    · subst k; rfl
    · simp only [formal,e,ite_false]; exact ih (by omega)

private theorem eval_congr (ext : Ext) (P : Expr) (U V : Coefficients) (n : Nat)
    (h : ∀ k ≤ n, U k = V k) : eval ext U P n = eval ext V P n := by
  induction P generalizing n with
  | known => rfl
  | var i => simp only [eval,h n le_rfl]
  | add a b ha hb | mul a b ha hb =>
    first | exact congrArg₂ (·+·) (ha n h) (hb n h) | (
      funext z
      apply Finset.sum_congr rfl
      intro k hk
      rw [ha k (fun j hj => h j (by have := Finset.mem_range.mp hk; omega)),
          hb (n-k) (fun j hj => h j (by omega))])
  | neg a ha | dx _ a ha => simp only [eval,ha n h]

theorem series_succ (ext : Ext) (P : Slot → Expr) (ini : Slot → Field) (n : Nat) (i : Slot) :
    series ext P ini (n+1) i =
      fun z => eval ext (series ext P ini) (P i) n z / ((n:ℂ)+1) := by
  change formal ext P ini (n+1) (n+1) i = _
  simp only [formal,ite_true]
  rw [eval_congr ext (P i) _ _ n (agree ext P ini n)]

/-- A uniform Nagumo estimate for every coefficient of the actual collar
recurrence on a complex angular chart centered at zero. K and B control
only the supplied background and the initial fields. -/
theorem formal_collar_bound (d : Background) (ext : Ext) (ini : Slot → Field)
    (R K B : ℝ) (hr : R ≤ 1) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hi : ∀ i, Hol R (ini i) ∧ Bound R 0 K (ini i))
    (hd : ∀ i, Raw ext R K B (rhs d i)) :
    ∃ M > 0, ∃ L > 0, (∀ i, Inputs ext R L M (rhs d i)) ∧ ∀ n i, Control R L M n 0 (series ext (rhs d) ini n i) := by
  let M := 2*K+1
  let S := ∑ i : Slot, cost M (rhs d i)
  let L := 4*B + 3*S + 1
  have hm : 1 ≤ M := by dsimp [M]; linarith
  have hm0 : 0 ≤ M := by linarith
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => cost_nonneg _ hm0 _
  have hl : 0 < L := by dsimp [L]; positivity
  have hc (i) : cost M (rhs d i) ≤ S :=
    Finset.single_le_sum (fun j _ => cost_nonneg M hm0 (rhs d j)) (Finset.mem_univ i)
  have hinputs i := raw_inputs (rhs d i) hr hk hb
    (show 4*B ≤ L by dsimp [L]; linarith)
    (show 2*K ≤ M by dsimp [M]; linarith) (hd i)
  refine ⟨M,by linarith,L,hl,hinputs,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    cases n with
    | zero =>
      refine ⟨(hi i).1,?_⟩
      intro z hz
      have hh := (hi i).2 z hz
      simpa [series,formal,scale,weight,M] using
        (show ‖ini i z‖ ≤ (2*K+1)*(2:ℝ)⁻¹ by simp only [pow_zero,mul_one] at hh; linarith)
    | succ n =>
      have hinput := raw_inputs (rhs d i) hr hk hb
        (show 4*B ≤ L by dsimp [L]; linarith)
        (show 2*K ≤ M by dsimp [M]; linarith) (hd i)
      let U := series ext (rhs d) ini
      have ha := expression_majorant ext U R L M hr hl.le hm0 _ n (collar_first_order d i)
        hinput (fun k hkn => ih k (Nat.lt_succ_of_le hkn))
      have h1 := promote (b := 1) hr hl.le (cost_nonneg M hm0 _) (collar_first_order d i) ha
      rw [series_succ]
      refine ⟨fun z hz => (h1.1 z hz).div analyticAt_const (by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)),?_⟩
      intro z hz
      have hw := weight_step n
      have hh := h1.2 z hz
      simp only [scale,pow_one] at hh
      have hnorm : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
        rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
      simp only [norm_div,hnorm,Nat.add_zero,scale,pow_zero,mul_one]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
      apply hh.trans
      have cpos := cost_nonneg M hm0 (rhs d i)
      have cc : 3*cost M (rhs d i) ≤ M*L := by
        have hl' : 3*S ≤ L := by dsimp [L]; linarith
        nlinarith [hc i,mul_nonneg (sub_nonneg.mpr hm) hl.le]
      have hstep : cost M (rhs d i)*weight n ≤ M*L*weight (n+1) := by
        nlinarith [mul_nonneg cpos (sub_nonneg.mpr hw),
          mul_nonneg (sub_nonneg.mpr cc) (weight_pos (n+1)).le]
      rw [pow_succ]
      calc
        _ = (cost M (rhs d i)*weight n)*(L^n*((n:ℝ)+1)) := by ring
        _ ≤ (M*L*weight (n+1))*(L^n*((n:ℝ)+1)) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = _ := by ring
end Treelabs.Cauchy
