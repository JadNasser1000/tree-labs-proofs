import VariationMesh

namespace ModularTwelve
open Set Filter Real MeasureTheory
open scoped Topology

/-- Changing the sample within each unit cell costs at most one more total
variation. The comparison is uniform over the entire infinite sequence. -/
theorem controlled_offset_quadrature {θ : ℝ} (hθ : θ∈Icc 0 1) {f V : ℝ → ℝ} {C : ℝ}
    (fi : IntegrableOn f (Ioi 0)) (fn : ∀ x : ℝ,0≤x → 0≤f x)
    (inc : ∀ x y : ℝ,0≤x → x≤y → |f y-f x|≤V y-V x)
    (cap : ∀ x : ℝ,0≤x → V x-V 0≤C) :
    Summable (fun n : ℕ => f ((n:ℝ)+θ)) ∧
    |(∑' n : ℕ,f ((n:ℝ)+θ))-(∫ x in Ioi (0:ℝ),f x)|≤2*C := by
  obtain ⟨sm,em⟩ := controlled_midpoint_quadrature fi fn inc cap
  let h := fun n : ℕ => f ((n:ℝ)+θ)-f ((n:ℝ)+1/2)
  have mono {a b : ℝ} (ap : 0≤a) (ab : a≤b) : V a≤V b := sub_nonneg.mp ((abs_nonneg _).trans (inc a b ap ab))
  have cell (n : ℕ) : |h n|≤V ((n:ℝ)+1)-V n := by
    let a : ℝ := (n:ℝ)+θ
    let b : ℝ := (n:ℝ)+1/2
    have A : a∈Icc (n:ℝ) ((n:ℝ)+1) := ⟨by dsimp [a]; linarith only [hθ.1],by dsimp [a]; linarith only [hθ.2]⟩
    have B : b∈Icc (n:ℝ) ((n:ℝ)+1) := by dsimp [b]; constructor <;> linarith
    change |f a-f b|≤_
    rcases le_total b a with l|l
    · exact (inc _ _ ((Nat.cast_nonneg n).trans B.1) l).trans (sub_le_sub (mono ((Nat.cast_nonneg n).trans A.1) A.2) (mono (Nat.cast_nonneg n) B.1))
    · rw [abs_sub_comm]; exact (inc _ _ ((Nat.cast_nonneg n).trans A.1) l).trans (sub_le_sub (mono ((Nat.cast_nonneg n).trans B.1) B.2) (mono (Nat.cast_nonneg n) A.1))
  have bound (n : ℕ) : ∑ j ∈ Finset.range n,|h j|≤V n-V 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,Nat.cast_succ]; linarith only [ih,cell n]
  have absSum : Summable (fun n => |h n|) := summable_of_sum_range_le (fun _ => abs_nonneg _)
    (fun n => (bound n).trans (cap n (Nat.cast_nonneg n)))
  have H : Summable h := Summable.of_abs absSum
  have delta := le_of_tendsto absSum.hasSum.tendsto_sum_nat (Eventually.of_forall (fun n => (bound n).trans (cap n (Nat.cast_nonneg n))))
  have all := H.add sm
  have eq : (fun n : ℕ => h n+f ((n:ℝ)+1/2))= (fun n : ℕ => f ((n:ℝ)+θ)) := funext (fun n => by dsimp [h]; ring)
  refine ⟨by simpa only [←eq] using all,?_⟩
  rw [←congrArg tsum eq,H.tsum_add sm,add_sub_assoc]
  have T : |∑' n,h n|≤∑' n,|h n| := by simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm (f:=h) (by simpa only [Real.norm_eq_abs] using absSum))
  exact (abs_add_le _ _).trans ((add_le_add (T.trans delta) em).trans_eq (by ring))

end ModularTwelve
