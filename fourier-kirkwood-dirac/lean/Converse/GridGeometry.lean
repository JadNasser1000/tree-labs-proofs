module
public import Converse.FourierGrid
public import Converse.PrimeGeometry
@[expose] public section

noncomputable section
open scoped Classical
namespace Spriet.Converse.Grid
open Eq12
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem inv_mul_point (a₀ a : ZMod p) (b₀ b : ZMod q) :
    (point a₀ b₀)⁻¹ * point a b = point (a-a₀) (b-b₀) := by
  change Multiplicative.ofAdd ((-a₀,-b₀)+(a,b)) = _
  simp [point,sub_eq_neg_add]

private theorem zsub {n : ℕ} [NeZero n] (u v t : ZMod n) :
    AddChar.zmod n (u-v) t = AddChar.zmod n u t / AddChar.zmod n v t := by
  change (AddChar.zmodHom (n := n)) (u-v) t = _
  rw [AddChar.map_sub_eq_div,AddChar.div_apply']
  rfl

theorem chi_div (c c₀ : ZMod p) (d d₀ : ZMod q) :
    chi c d * (chi c₀ d₀)⁻¹ = chi (c-c₀) (d-d₀) := by
  apply MonoidHom.ext
  intro x
  change (AddChar.zmod p c x.toAdd.1 * AddChar.zmod q d x.toAdd.2) *
    (AddChar.zmod p c₀ x.toAdd.1 * AddChar.zmod q d₀ x.toAdd.2)⁻¹ =
    AddChar.zmod p (c-c₀) x.toAdd.1 * AddChar.zmod q (d-d₀) x.toAdd.2
  rw [zsub,zsub]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem ztriv {n : ℕ} [NeZero n] (c : ZMod n) (h : ∀ a, AddChar.zmod n c a = 1) : c = 0 := by
  apply AddChar.zmod_injective (n := n)
  apply DFunLike.ext
  intro a
  simpa only [AddChar.zmod_zero,one_apply] using h a

theorem axis_annihilator (H : Subgroup (Grid p q)) {u v : Prop}
    (shape : ∀ a b, point a b ∈ H ↔ (u ∨ a=0) ∧ (v ∨ b=0))
    (c : ZMod p) (d : ZMod q) :
    chi c d ∈ annihilator H ↔ (u → c=0) ∧ (v → d=0) := by
  constructor
  · intro h
    constructor
    · intro hu
      apply ztriv
      intro a
      have z := h (point a 0) ((shape _ _).mpr ⟨Or.inl hu,Or.inr rfl⟩)
      simpa [chi,point] using z
    · intro hv
      apply ztriv
      intro b
      have z := h (point 0 b) ((shape _ _).mpr ⟨Or.inr rfl,Or.inl hv⟩)
      simpa [chi,point] using z
  · rintro ⟨h₁,h₂⟩ g hg
    obtain ⟨a,b⟩ := g
    obtain ⟨hl,hr⟩ := (shape a b).mp hg
    change AddChar.zmod p c a * AddChar.zmod q d b = 1
    rcases hl with h|rfl <;> rcases hr with k|rfl <;> simp [*]

private theorem zscale {n : ℕ} [NeZero n] (d s a : ZMod n) :
    AddChar.zmod n d (s*a) = AddChar.zmod n (s*d) a := by
  simp [AddChar.zmod,mul_left_comm,mul_assoc]

theorem line_annihilator (H : Subgroup (Grid p p)) (s : ZMod p)
    (shape : ∀ a b, point a b ∈ H ↔ b=s*a) (c d : ZMod p) :
    chi c d ∈ annihilator H ↔ c+s*d=0 := by
  have he (t) : chi c d (point t (s*t)) = AddChar.zmod p (c+s*d) t := by
    change AddChar.zmod p c t * AddChar.zmod p d (s*t) = _
    rw [zscale,AddChar.zmod_add]
    rfl
  constructor
  · intro h
    exact ztriv _ fun a => (he a).symm.trans (h _ ((shape _ _).mpr rfl))
  · intro h g hg
    obtain ⟨a,b⟩ := g
    have hb := (shape a b).mp hg
    subst b
    change chi c d (point a (s*a)) = 1
    simpa [h] using he a
end Spriet.Converse.Grid
