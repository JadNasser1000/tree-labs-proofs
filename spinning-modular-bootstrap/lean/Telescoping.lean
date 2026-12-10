import CardyPlane

namespace ModularTwelve
open Real Filter Set MeasureTheory
open scoped ENNReal Topology

private theorem finite_telescope (a : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N,∑ j ∈ Finset.range N,
      (a i j-a (i+1) j-a i (j+1)+a (i+1) (j+1))) =
      a 0 0-a N 0-a 0 N+a N N := by
  have line (b : ℕ → ℝ) : (∑ i ∈ Finset.range N, (b i-b (i+1)))=b 0-b N := by
    have H := Finset.sum_range_sub b N
    linarith only [H,show (∑ i ∈ Finset.range N,(b i-b (i+1))) =
      -(∑ i ∈ Finset.range N,(b (i+1)-b i)) by rw [←Finset.sum_neg_distrib]; simp]
  have inner (i : ℕ) : (∑ j ∈ Finset.range N,(a i j-a (i+1) j-a i (j+1)+a (i+1) (j+1))) =
      (a i 0-a (i+1) 0)-(a i N-a (i+1) N) := by
    rw [←line (fun j => a i j-a (i+1) j)]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [inner]
  rw [Finset.sum_sub_distrib,line (fun i => a i 0),line (fun i => a i N)]
  ring

private theorem escape {u : ℕ → ℝ × ℝ} {p : ℝ × ℝ → ℝ} (cp : Continuous p)
    (hu : Tendsto (p ∘ u) atTop atTop) : Tendsto u atTop (cocompact _) := by
  apply Filter.hasBasis_cocompact.tendsto_right_iff.2
  intro K hK
  obtain ⟨b,hb⟩ := (hK.image cp).bddAbove
  filter_upwards [hu.eventually_gt_atTop b] with n hn
  exact fun h => (not_le_of_gt hn) (hb (mem_image_of_mem _ h))

/-- Rectangular telescoping of the physical shifts recovers the unshifted value.
Riemann–Lebesgue decay suffices for all three edges of the finite rectangle. -/
theorem physical_telescope {α : ℝ} (hα : 0<α) (f : ℝ × ℝ → ℝ)
    (hf : Tendsto f (cocompact _) (𝓝 0)) (p : ℝ × ℝ) (hx : 0≤p.1) (hy : 0≤p.2) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,∑ j ∈ Finset.range N,
      mixedDifference α f (coordinateShift α i j p)) atTop (𝓝 (f p)) := by
  let coord := fun (t : ℝ) (n : ℕ) => shiftedRadius α n t
  have zero (t : ℝ) (ht : 0≤t) : coord t 0=t := by simp [coord,shiftedRadius,Real.sqrt_sq ht]
  have step (t : ℝ) (i : ℕ) : shiftedRadius α 1 (coord t i)=coord t (i+1) := by
    dsimp [coord,shiftedRadius]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring_nf
  have lim (t : ℝ) : Tendsto (coord t) atTop atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    apply tendsto_atTop_mono _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const hα)
    intro n
    exact le_add_of_nonneg_left (sq_nonneg t)
  let a := fun i j => f (coord p.1 i,coord p.2 j)
  have x : Tendsto (fun n => a n 0) atTop (𝓝 0) := hf.comp
    (escape (p:=Prod.fst) continuous_fst (lim p.1))
  have y : Tendsto (fun n => a 0 n) atTop (𝓝 0) := hf.comp
    (escape (p:=Prod.snd) continuous_snd (lim p.2))
  have z : Tendsto (fun n => a n n) atTop (𝓝 0) := hf.comp
    (escape (p:=Prod.fst) continuous_fst (lim p.1))
  have hh := (((tendsto_const_nhds (x:=a 0 0)).sub x).sub y).add z
  simp only [sub_zero,add_zero] at hh
  have a0 : a 0 0=f p := by simp [a,zero _ hx,zero _ hy]
  rw [a0] at hh
  apply hh.congr
  intro N
  rw [←a0,←finite_telescope a N]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = f (coord p.1 i,coord p.2 j)-f (shiftedRadius α 1 (coord p.1 i),coord p.2 j)-
    f (coord p.1 i,shiftedRadius α 1 (coord p.2 j))+f (shiftedRadius α 1 (coord p.1 i),shiftedRadius α 1 (coord p.2 j))
  simp only [step,a]

theorem absolute_telescope {α : ℝ} (hα : 0<α) (f : ℝ × ℝ → ℝ)
    (hf : Tendsto f (cocompact _) (𝓝 0)) (p : ℝ × ℝ) (hx : 0≤p.1) (hy : 0≤p.2) :
    ENNReal.ofReal |f p| ≤ ∑' i : ℕ,∑' j : ℕ,ENNReal.ofReal |mixedDifference α f (coordinateShift α i j p)| := by
  let V := fun (i j : ℕ) => mixedDifference α f (coordinateShift α i j p)
  have lim := (ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp (physical_telescope hα f hf p hx hy)
  apply le_of_tendsto lim
  filter_upwards with N
  have h1 : |∑ i ∈ Finset.range N,∑ j ∈ Finset.range N,V i j| ≤
       ∑ i ∈ Finset.range N,∑ j ∈ Finset.range N,|V i j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  apply (ENNReal.ofReal_le_ofReal h1).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))]
  apply (Finset.sum_le_sum _).trans (sum_le_tsum (Finset.range N))
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
  exact sum_le_tsum (Finset.range N)

end ModularTwelve
