module
public import Eq12.FiniteConvex
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section
noncomputable section
open scoped Classical ComplexOrder
namespace Spriet.Eq12
variable {F : Type*} [CommGroup F] [Fintype F] [DecidableEq F]

/-- Ordinary finite KD-positive density matrices, with Mathlib's trace and positivity. -/
def finiteStates : Set (FinOp F) := {B | B.IsPositive ∧ LinearMap.trace ℂ _ B.toLinearMap = 1 ∧
  ∀ x γ, 0 ≤ (finiteKD B x γ).re ∧ (finiteKD B x γ).im = 0}

/-- The unit rank-one members of the finite KD-positive state space. -/
def finitePure : Set (FinOp F) := {B | B ∈ finiteStates ∧
  ∃ v : EuclideanSpace ℂ F, ‖v‖ = 1 ∧ B = InnerProductSpace.rankOne ℂ v v}

theorem packet_pure (H : Subgroup F) (a : F) (η : F →* Circle) : packetProjector H a η ∈ finitePure := by
  refine ⟨⟨InnerProductSpace.isPositive_rankOne_self _,?_,?_⟩,_,finitePacket_unit H a η,rfl⟩
  · change LinearMap.trace ℂ _ (InnerProductSpace.rankOne ℂ (finitePacket H a η) (finitePacket H a η)).toLinearMap = 1
    rw [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, finitePacket_unit]
    simp
  · intro x γ
    rw [packet_symbol]
    split <;> simp

theorem convex_finiteStates : Convex ℝ (finiteStates (F := F)) := by
  intro X hX Y hY a c ha hc hsum
  obtain ⟨xp,xt,xk⟩ := hX
  obtain ⟨yp,yt,yk⟩ := hY
  refine ⟨?_,?_,?_⟩
  · have h1 := xp.smul_of_nonneg (show 0 ≤ (a : ℂ) from Complex.zero_le_real.mpr ha)
    have h2 := yp.smul_of_nonneg (show 0 ≤ (c : ℂ) from Complex.zero_le_real.mpr hc)
    exact h1.add h2
  · change LinearMap.trace ℂ _ ((a : ℂ) • X.toLinearMap + (c : ℂ) • Y.toLinearMap) = _
    rw [map_add,map_smul,map_smul,xt,yt,smul_eq_mul,smul_eq_mul,mul_one,mul_one,← Complex.ofReal_add,hsum,Complex.ofReal_one]
  · intro x γ
    have he : finiteKD (a • X + c • Y) x γ = (a : ℂ) * finiteKD X x γ + (c : ℂ) * finiteKD Y x γ := by
      change finiteKD ((a : ℂ) • X + (c : ℂ) • Y) x γ = _
      simp only [finiteKD,add_apply,smul_apply,inner_add_right,inner_smul_right]
      ring
    rw [he]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero,(xk x γ).2,(yk x γ).2,mul_zero]
    exact ⟨add_nonneg (mul_nonneg ha (xk x γ).1) (mul_nonneg hc (yk x γ).1),True.intro⟩

/-- Exact finite state-space equality for linearly ordered subgroups. -/
theorem finite_hull_eq (chain : ∀ H K : Subgroup F, H ≤ K ∨ K ≤ H) :
    finiteStates (F := F) = convexHull ℝ finitePure := by
  apply Set.Subset.antisymm
  · intro B h
    obtain ⟨hp,ht,hn⟩ := h
    apply convexHull_mono (𝕜 := ℝ) (s := {P : FinOp F | ∃ H a η, P = packetProjector H a η}) ?_ (finite_packet_hull chain B hp.isSelfAdjoint ht hn)
    rintro P ⟨H,a,η,rfl⟩
    exact packet_pure H a η
  · exact convexHull_min (fun _ h => h.1) convex_finiteStates

/-- DLR Theorem 6.1 for every cyclic finite group of prime-power cardinality, including
the trivial group when k = 0. No external finite convex result is assumed. -/
theorem prime_power_hull_eq [IsCyclic F] {p k : ℕ} (hp : p.Prime) (hF : Nat.card F = p^k) :
    finiteStates (F := F) = convexHull ℝ finitePure := by
  apply finite_hull_eq
  intro H K
  have hd (L : Subgroup F) : ∃ j ≤ k, Nat.card L = p^j :=
    (Nat.dvd_prime_pow hp).mp (hF ▸ L.card_subgroup_dvd_card)
  obtain ⟨i,_,hi⟩ := hd H
  obtain ⟨j,_,hj⟩ := hd K
  simp only [IsCyclic.subgroup_le_iff_card_dvd,hi,hj]
  exact (le_total i j).imp (pow_dvd_pow p) (pow_dvd_pow p)

end Spriet.Eq12
