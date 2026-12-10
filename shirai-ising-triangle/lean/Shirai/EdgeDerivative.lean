module

public import Shirai.Powers
public import Shirai.Comparison
public import Mathlib.Analysis.Calculus.Deriv.Inv
import all Shirai.HeatBath
import all Shirai.Powers
import all Shirai.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace Shirai

open Filter Topology

/-- Only the 01 edge varies. The two fixed parameters are the 02 and 12 edges. -/
def along (b c a : ℝ) : Bonds := ⟨a, b, c⟩

noncomputable def power01 (b c : ℝ) (n : ℕ) (i : Site) (a : ℝ) : ℝ :=
  (qRow (along b c a))^[n] (fun _ => 1) i

/-- Value and ordinary real derivative of a rational expression at a point. -/
structure Jet where
  val : ℝ
  slope : ℝ

namespace Jet
def fixed (x : ℝ) : Jet := ⟨x, 0⟩
noncomputable def plus (x y : Jet) : Jet := ⟨x.val + y.val, x.slope + y.slope⟩
noncomputable def minus (x y : Jet) : Jet := ⟨x.val - y.val, x.slope - y.slope⟩
noncomputable def times (x y : Jet) : Jet := ⟨x.val * y.val, x.slope * y.val + x.val * y.slope⟩
noncomputable def over (x y : Jet) : Jet :=
  ⟨x.val / y.val, (x.slope * y.val - x.val * y.slope) / y.val^2⟩

def Tracks (z : Jet) (f : ℝ → ℝ) (a : ℝ) : Prop := z.val = f a ∧ HasDerivAt f z.slope a

private theorem tracks_fixed (v a : ℝ) : (fixed v).Tracks (fun _ => v) a :=
  ⟨rfl, hasDerivAt_const _ _⟩

variable {x y : Jet} {f g : ℝ → ℝ} {a : ℝ}
private theorem Tracks.add' (h : x.Tracks f a) (k : y.Tracks g a) :
    (x.plus y).Tracks (fun t => f t + g t) a :=
  ⟨congrArg₂ (·+·) h.1 k.1, h.2.add k.2⟩
private theorem Tracks.sub' (h : x.Tracks f a) (k : y.Tracks g a) :
    (x.minus y).Tracks (fun t => f t - g t) a :=
  ⟨congrArg₂ (·-·) h.1 k.1, h.2.sub k.2⟩
private theorem Tracks.mul' (h : x.Tracks f a) (k : y.Tracks g a) :
    (x.times y).Tracks (fun t => f t * g t) a :=
  ⟨congrArg₂ (·*·) h.1 k.1, by simpa only [times, h.1, k.1] using h.2.fun_mul k.2⟩
private theorem Tracks.div' (h : x.Tracks f a) (k : y.Tracks g a) (hn : g a ≠ 0) :
    (x.over y).Tracks (fun t => f t / g t) a :=
  ⟨congrArg₂ (·/·) h.1 k.1, by simpa only [over, h.1, k.1] using h.2.fun_div k.2 hn⟩
end Jet

def incidentJet (b c a : ℝ) : Site → Jet
  | .zero => ⟨a, 1⟩
  | .one => Jet.fixed c
  | .two => Jet.fixed b

private theorem incident_tracks (b c a : ℝ) (i : Site) :
    (incidentJet b c a i).Tracks (fun t => (along b c t).forward i) a := by
  cases i
  · exact ⟨rfl, hasDerivAt_id a⟩
  · exact Jet.tracks_fixed c a
  · exact Jet.tracks_fixed b a

private theorem incident_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Site) :
    0 < (along b c a).forward i := by cases i <;> assumption

/-- On an open neighborhood of a physical parameter all incident fields, coefficient
denominators, and one-step row-sum denominators are strictly positive, simultaneously. -/
theorem denominators_near {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∀ᶠ t in 𝓝 a, ∀ i : Site, let x := (along b c t).forward i
                             let y := (along b c t).forward (prev i)
                             0 < x + y ∧ 0 < x * y + 1 ∧ 0 < (x + y) * (x * y + 1) := by
  filter_upwards [lt_mem_nhds (show 0 < a by linarith)] with t ht i
  have h (k : Site) := incident_pos ht (show 0 < b by linarith) (show 0 < c by linarith) k
  have hs := add_pos (h i) (h (prev i))
  have hp := add_pos (mul_pos (h i) (h (prev i))) zero_lt_one
  exact ⟨hs, hp, mul_pos hs hp⟩

noncomputable def coeffJet (x y : Jet) : Jet :=
  (y.times ((x.times x).minus (.fixed 1))).over ((x.plus y).times ((x.times y).plus (.fixed 1)))

private theorem coeff_tracks {x y : Jet} {f g : ℝ → ℝ} {a : ℝ}
    (hf : x.Tracks f a) (hg : y.Tracks g a) (hp : 0 < f a) (hq : 0 < g a) :
    (coeffJet x y).Tracks (fun t => coeff (f t) (g t)) a := by
  have one := Jet.tracks_fixed 1 a
  have H := (hg.mul' ((hf.mul' hf).sub' one)).div'
    ((hf.add' hg).mul' ((hf.mul' hg).add' one))
    (ne_of_gt (mul_pos (add_pos hp hq) (add_pos (mul_pos hp hq) zero_lt_one)))
  simpa only [coeffJet, coeff, pow_two] using H

noncomputable def nextJet (b c a : ℝ) (i : Site) :=
  coeffJet (incidentJet b c a i) (incidentJet b c a (prev i))
noncomputable def prevJet (b c a : ℝ) (i : Site) :=
  coeffJet (incidentJet b c a (prev i)) (incidentJet b c a i)

private theorem next_tracks {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Site) :
    (nextJet b c a i).Tracks (fun t => qNext (along b c t) i) a :=
  coeff_tracks (incident_tracks _ _ _ _) (incident_tracks _ _ _ _)
    (incident_pos ha hb hc _) (incident_pos ha hb hc _)

private theorem prev_tracks {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Site) :
    (prevJet b c a i).Tracks (fun t => qPrev (along b c t) i) a :=
  coeff_tracks (incident_tracks _ _ _ _) (incident_tracks _ _ _ _)
    (incident_pos ha hb hc _) (incident_pos ha hb hc _)

noncomputable def cycleAJet (b c a : ℝ) : Jet :=
  let f := nextJet b c a
  let g := prevJet b c a
  (((f .zero).times (g .one)).plus ((f .one).times (g .two))).plus ((f .two).times (g .zero))
noncomputable def cycleBJet (b c a : ℝ) : Jet :=
  let f := nextJet b c a
  let g := prevJet b c a
  (((f .zero).times (f .one)).times (f .two)).plus (((g .zero).times (g .one)).times (g .two))

theorem cycleA_hasDerivAt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasDerivAt (fun t => cycleA (along b c t)) (cycleAJet b c a).slope a := by
  have f := next_tracks ha hb hc
  have g := prev_tracks ha hb hc
  exact ((((f .zero).mul' (g .one)).add' ((f .one).mul' (g .two))).add' ((f .two).mul' (g .zero))).2

theorem cycleB_hasDerivAt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasDerivAt (fun t => cycleB (along b c t)) (cycleBJet b c a).slope a := by
  have f := next_tracks ha hb hc
  have g := prev_tracks ha hb hc
  exact ((((f .zero).mul' (f .one)).mul' (f .two)).add' (((g .zero).mul' (g .one)).mul' (g .two))).2

noncomputable def powerJet (b c a : ℝ) : ℕ → Site → Jet
  | 0, _ => Jet.fixed 1
  | n + 1, i => ((nextJet b c a i).times (powerJet b c a n (next i))).plus
      ((prevJet b c a i).times (powerJet b c a n (prev i)))

private theorem power_tracks {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) (i : Site) :
    (powerJet b c a n i).Tracks (power01 b c n i) a := by
  induction n generalizing i with
  | zero => exact Jet.tracks_fixed 1 a
  | succ n ih =>
    have h := ((next_tracks ha hb hc i).mul' (ih (next i))).add'
              ((prev_tracks ha hb hc i).mul' (ih (prev i)))
    have unfoldStep : power01 b c (n + 1) i = fun t => qNext (along b c t) i * power01 b c n (next i) t +
        qPrev (along b c t) i * power01 b c n (prev i) t := by
      funext t
      simp only [power01, Function.iterate_succ_apply', qRow]
    rw [unfoldStep]
    exact h

/-- The slope is the explicit rational jet, also for n=0, 1, 2, without sign assumptions. -/
theorem power01_hasDerivAt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) (i : Site) :
    HasDerivAt (power01 b c n i) (powerJet b c a n i).slope a :=
  (power_tracks ha hb hc n i).2

end Shirai
