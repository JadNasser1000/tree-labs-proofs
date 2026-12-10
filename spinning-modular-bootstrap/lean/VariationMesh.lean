import GreenIdentity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace ModularTwelve
open Set Filter Real MeasureTheory
open scoped Topology

/-- A uniform midpoint quadrature error on the whole positive half-line.
The increasing control bounds every increment of the physical kernel, including jumps. -/
theorem controlled_midpoint_quadrature {f V : ℝ → ℝ} {C : ℝ}
    (fi : IntegrableOn f (Ioi 0)) (fn : ∀ x : ℝ,0≤x → 0≤f x)
    (inc : ∀ x y : ℝ,0≤x → x≤y → |f y-f x|≤V y-V x)
    (cap : ∀ x : ℝ,0≤x → V x-V 0≤C) :
    Summable (fun n : ℕ => f ((n:ℝ)+1/2)) ∧
    |(∑' n : ℕ,f ((n:ℝ)+1/2))-(∫ x in Ioi (0:ℝ),f x)|≤C := by
  have mono {x y : ℝ} (xp : 0≤x) (xy : x≤y) : V x≤V y :=
    sub_nonneg.mp ((abs_nonneg _).trans (inc x y xp xy))
  have ii {a b : ℝ} (h : 0≤a) (ab : a≤b) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr (fi.mono_set (fun _ hx => h.trans_lt hx.1))
  have cell (n : ℕ) : |f ((n:ℝ)+1/2)-(∫ x in (n:ℝ)..((n:ℝ)+1),f x)|≤V ((n:ℝ)+1)-V n := by
    let a : ℝ := n
    let m := a+1/2
    let k := V (a+1)-V a
    have ap : 0≤a := by dsimp [a]; positivity
    have mm : m∈Icc a (a+1) := by dsimp only [m]; constructor <;> linarith
    have pt {t : ℝ} (ht : t∈Icc a (a+1)) : |f m-f t|≤k := by
      rcases le_total t m with lt|gt
      · exact (inc t m (ap.trans ht.1) lt).trans (sub_le_sub (mono (ap.trans mm.1) mm.2) (mono ap ht.1))
      · rw [abs_sub_comm]
        exact (inc m t (ap.trans mm.1) gt).trans (sub_le_sub (mono (ap.trans ht.1) ht.2) (mono ap mm.1))
    have ab : a≤a+1 := by linarith
    have i := ii ap ab
    have T := intervalIntegral.integral_mono_on ab ((intervalIntegrable_const (c:=f m)).sub i).abs
      (intervalIntegrable_const (c:=k)) (fun t ht => pt ht)
    have B := (intervalIntegral.abs_integral_le_integral_abs (f:=fun t => f m-f t) ab).trans T
    rw [intervalIntegral.integral_sub intervalIntegrable_const i,intervalIntegral.integral_const,
      intervalIntegral.integral_const,show a+1-a=1 by ring] at B
    simpa only [smul_eq_mul,one_mul] using B
  have block ( n : ℕ) : |(∑ j ∈ Finset.range n,f ((j:ℝ)+1/2))-(∫ x in (0:ℝ)..n,f x)|≤V n-V 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : 0≤(n:ℝ) := by positivity
      have hs : (n:ℝ)≤(n:ℝ)+1 := by linarith
      rw [Nat.cast_succ,Finset.sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals (ii le_rfl h0) (ii h0 hs)]
      rw [show (∑ j ∈ Finset.range n,f ((j:ℝ)+1/2))+f ((n:ℝ)+1/2)-((∫ x in (0:ℝ)..n,f x)+(∫ x in (n:ℝ)..(n:ℝ)+1,f x))=
        ((∑ j ∈ Finset.range n,f ((j:ℝ)+1/2))-(∫ x in (0:ℝ)..n,f x))+
        (f ((n:ℝ)+1/2)-(∫ x in (n:ℝ)..(n:ℝ)+1,f x)) by ring]
      exact (abs_add_le _ _).trans ((add_le_add ih (cell n)).trans_eq (by ring))
  have bound (n : ℕ) := (block n).trans (cap n (Nat.cast_nonneg n))
  have sum : Summable (fun n : ℕ => f ((n:ℝ)+1/2)) := by
    apply summable_of_sum_range_le (c:=(∫ x in Ioi (0:ℝ),f x)+C) (fun n => fn _ (by positivity))
    intro n
    have h := (abs_le.mp (bound n)).2
    have val := setIntegral_mono_set fi (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => fn t (le_of_lt ht)))
      (s:=Ioc 0 (n:ℝ)) (ae_of_all _ (fun _ hz => hz.1))
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)] at h
    linarith only [h,val]
  refine ⟨sum,?_⟩
  apply le_of_tendsto (sum.hasSum.tendsto_sum_nat.sub (intervalIntegral_tendsto_integral_Ioi 0 fi tendsto_natCast_atTop_atTop)).abs
  exact Eventually.of_forall bound

end ModularTwelve
