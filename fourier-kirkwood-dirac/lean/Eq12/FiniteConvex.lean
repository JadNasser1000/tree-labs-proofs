module
public import Eq12.FinitePackets

@[expose] public section
noncomputable section
open scoped Classical ComplexConjugate
namespace Spriet.Eq12

universe u
variable {F : Type u} [CommGroup F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem finite_characters : Finite (F →* Circle) := by
  let e (γ : F →* Circle) : F →* ℂ := Circle.coeHom.comp γ
  have h : Function.Injective e := fun _ _ he => MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun he x)
  exact ((linearIndependent_monoidHom F ℂ).comp e h).finite

omit [DecidableEq F] [Fintype F] in
theorem rep_fiber (H : Subgroup F) (a : F ⧸ H) (x : F) :
    a.out⁻¹*x ∈ H ↔ a = QuotientGroup.mk x := by
  rw [← QuotientGroup.eq,QuotientGroup.out_eq']

theorem finiteKD_sum {J : Type*} [Fintype J] (c : J → ℝ) (P : J → FinOp F) (x : F) (γ : F →* Circle) :
    finiteKD (∑ j, c j • P j) x γ = ∑ j, (c j : ℂ) * finiteKD (P j) x γ := by
  simp only [finiteKD,sum_apply,smul_apply,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ * inner ℂ (EuclideanSpace.single x 1) ((c i : ℂ) • (P i (fourierVector γ))) = _
  rw [inner_smul_right]
  ring

/-- A single positive periodic layer is the KD array of an explicit nonnegative
linear combination of actual normalized packet projectors. -/
theorem layer_sum [Finite (F →* Circle)] (H : Subgroup F) (g : F → (F →* Circle) → ℝ)
    (hp : periodic H (annihilator H) g) (x : F) (γ : F →* Circle) :
    let J := (F ⧸ H) × ((F →* Circle) ⧸ annihilator H)
    let : Fintype J := Fintype.ofFinite J
    let w (j : J) := (Fintype.card F : ℝ) * g j.1.out j.2.out
    let P (j : J) := packetProjector H j.1.out j.2.out
    (∑ j : J, (w j : ℂ) * finiteKD (P j) x γ) = (g x γ : ℂ) := by
  intro J _ w P
  let j : J := (QuotientGroup.mk x,QuotientGroup.mk γ)
  rw [Finset.sum_eq_single j]
  · have ha : j.1.out⁻¹*x ∈ H := (rep_fiber H j.1 x).mpr rfl
    have hb : j.2.out⁻¹*γ ∈ annihilator H := (rep_fiber _ j.2 γ).mpr rfl
    have hval : g x γ = g j.1.out j.2.out := by
      have h₁ := hp.1 j.1.out γ _ ha
      have h₂ := hp.2 j.1.out j.2.out _ hb
      simpa only [mul_inv_cancel_left] using h₁.trans (by simpa only [mul_inv_cancel_left] using h₂)
    have hd : γ*j.2.out⁻¹ ∈ annihilator H := mul_comm j.2.out⁻¹ γ ▸ hb
    simp only [w,P,packet_symbol,ha,hd,and_self,ite_true,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [hval]
    field_simp
  · intro k _ hne
    have hnot : ¬(k.1.out⁻¹*x ∈ H ∧ γ*k.2.out⁻¹ ∈ annihilator H) := by
      intro h
      exact hne (Prod.ext ((rep_fiber H k.1 x).mp h.1)
        ((rep_fiber _ k.2 γ).mp (mul_comm γ k.2.out⁻¹ ▸ h.2)))
    simp only [P,packet_symbol,ite_eq_right hnot,mul_zero]
  · simp

/-- Stronger cone form of the finite cyclic prime-power decomposition. Every self-adjoint
operator with nonnegative KD entries on a finite group whose subgroups form a chain is a
finite nonnegative combination of normalized coset-packet projectors. -/
theorem finite_packet_cone (chain : ∀ H K : Subgroup F, H ≤ K ∨ K ≤ H)
    (B : FinOp F) (hs : B.adjoint = B)
    (hn : ∀ x γ, 0 ≤ (finiteKD B x γ).re ∧ (finiteKD B x γ).im = 0) :
    ∃ (J : Type u) (_ : Fintype J) (w : J → ℝ) (H : J → Subgroup F)
      (a : J → F) (η : J → (F →* Circle)),
      (∀ j, 0 ≤ w j) ∧ B = ∑ j, w j • packetProjector (H j) (a j) (η j) := by
  obtain ⟨H,g,hp,hg,hq⟩ := finiteKD_layers chain B hs hn
  let := finite_characters (F := F)
  let I := Fin (Fintype.card F + 1)
  let C (i : I) := (F ⧸ H i) × ((F →* Circle) ⧸ annihilator (H i))
  let (i : I) : Fintype (C i) := Fintype.ofFinite _
  let J := (i : I) × C i
  let w (j : J) := (Fintype.card F : ℝ) * g j.1 j.2.1.out j.2.2.out
  let P (j : J) := packetProjector (H j.1) j.2.1.out j.2.2.out
  refine ⟨J,inferInstance,w,fun j => H j.1,fun j => j.2.1.out,fun j => j.2.2.out,
    fun j => mul_nonneg (Nat.cast_nonneg _) (hg _ _ _), ?_⟩
  apply finiteKD_injective
  intro x γ
  rw [finiteKD_sum,Fintype.sum_sigma]
  have he (i : I) := layer_sum (H i) (g i) (hp i) x γ
  change finiteKD B x γ = ∑ i : I, ∑ k : C i, (w ⟨i,k⟩ : ℂ) * finiteKD (P ⟨i,k⟩) x γ
  simp_rw [show ∀ i : I, (∑ k : C i, (w ⟨i,k⟩ : ℂ) * finiteKD (P ⟨i,k⟩) x γ) = (g i x γ : ℂ) from he]
  rw [← Complex.ofReal_sum,hq]
  exact Complex.ext rfl (by simp [(hn x γ).2])

/-- Trace one upgrades the cone coefficients to an actual convex combination of pure
Fourier-KD-positive states, in the usual finite-dimensional operator space. -/
theorem finite_packet_hull (chain : ∀ H K : Subgroup F, H ≤ K ∨ K ≤ H)
    (B : FinOp F) (hs : B.adjoint = B) (ht : LinearMap.trace ℂ _ B.toLinearMap = 1)
    (hn : ∀ x γ, 0 ≤ (finiteKD B x γ).re ∧ (finiteKD B x γ).im = 0) :
    B ∈ convexHull ℝ {P : FinOp F | ∃ H a η, P = packetProjector H a η} := by
  obtain ⟨J,_,w,H,a,η,hw,hB⟩ := finite_packet_cone chain B hs hn
  let P (j : J) := packetProjector (H j) (a j) (η j)
  have htr (j : J) : LinearMap.trace ℂ _ (P j).toLinearMap = 1 := by
    change LinearMap.trace ℂ _ (InnerProductSpace.rankOne ℂ (finitePacket (H j) (a j) (η j)) (finitePacket (H j) (a j) (η j))).toLinearMap = 1
    rw [InnerProductSpace.trace_rankOne,inner_self_eq_norm_sq_to_K,
      finitePacket_unit]
    simp
  have hw1 : ∑ j, w j = 1 := by
    rw [hB,ContinuousLinearMap.toLinearMap_sum,map_sum] at ht
    have htj (j : J) : LinearMap.trace ℂ _ ((w j • P j).toLinearMap) = (w j : ℂ) := by
      change LinearMap.trace ℂ _ ((w j : ℂ) • (P j).toLinearMap) = _
      rw [map_smul,htr,smul_eq_mul,mul_one]
    change (∑ j, LinearMap.trace ℂ _ ((w j • P j).toLinearMap)) = 1 at ht
    simp_rw [htj] at ht
    exact_mod_cast ht
  rw [hB]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ => hw j) hw1
    (fun j _ => subset_convexHull ℝ _ (show P j ∈ {Q : FinOp F | ∃ S r χ, Q = packetProjector S r χ} from ⟨_,_,_,rfl⟩))

end Spriet.Eq12
