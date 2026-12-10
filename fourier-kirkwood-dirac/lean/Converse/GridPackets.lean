module
public import Converse.GridGeometry
@[expose] public section

noncomputable section
open scoped Classical
open Spriet.Eq12
namespace Spriet.Converse.Grid
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

def axes (p q : ℕ) (u v : Bool) : Subgroup (Grid p q) :=
  ((if u then ⊤ else ⊥ : AddSubgroup (ZMod p)).prod (if v then ⊤ else ⊥ : AddSubgroup (ZMod q))).toSubgroup

theorem axes_shape (u v : Bool) (a : ZMod p) (b : ZMod q) :
    point a b ∈ axes p q u v ↔ (u=true ∨ a=0) ∧ (v=true ∨ b=0) := by
  cases u <;> cases v <;> simp [point,axes,AddSubgroup.mem_prod]

theorem chi_zero : chi (0 : ZMod p) (0 : ZMod q) = 1 := by
  apply MonoidHom.ext
  intro x
  simp [chi]

private theorem point_packet (b : ZMod q) (a : ZMod p) (j : ZMod q) :
    finitePacket (axes p q false false) (point 0 b) 1 (point a j) = if a=0 ∧ j=b then 1 else 0 := by
  have ha : axes p q false false = ⊥ := by
    ext z
    obtain ⟨x,y⟩ := z
    change point x y ∈ axes p q false false ↔ _
    rw [axes_shape]
    change (_ ∧ _) ↔ (x,y)=(0,0)
    simp
  change (if (point 0 b)⁻¹*point a j ∈ axes p q false false then _ else _) = _
  rw [inv_mul_point, axes_shape]
  simp [ha,sub_eq_zero]

/-- The row Fourier packet together with the other row deltas spans the good
position delta. This proves positivity can be obtained with zero-score packets. -/
theorem row_span (S : Submodule ℂ (EuclideanSpace ℂ (Grid p q)))
    (hmix : finitePacket (axes p q false true) (point 0 0) 1 ∈ S)
    (hpos : ∀ b : ZMod q, b ≠ 0 → finitePacket (axes p q false false) (point 0 b) 1 ∈ S) :
    finitePacket (axes p q false false) (point 0 0) 1 ∈ S := by
  let H := axes p q false true
  let u := finitePacket H (point 0 0) 1
  let D := fun b : ZMod q => finitePacket (axes p q false false) (point 0 b) 1
  let r := Real.sqrt (Fintype.card H : ℝ)
  have hr : r ≠ 0 := by dsimp [r]; positivity
  have total : ∑ b, D b = (r : ℂ) • u := by
    ext g
    obtain ⟨a,j⟩ := g
    change (∑ b, D b) (point a j) = _
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    simp only [D,point_packet]
    change _ = (r : ℂ) * (if (point 0 0)⁻¹*point a j ∈ H then ((r⁻¹ : ℝ) : ℂ) * ((1 : Grid p q →* Circle) (point a j) : ℂ) else 0)
    rw [inv_mul_point]
    change _ = _ * (if _ ∈ axes p q false true then _ else _)
    rw [axes_shape]
    by_cases h : a=0 <;> simp [h,hr]
  have whole : ∑ b, D b ∈ S := total ▸ S.smul_mem (r : ℂ) hmix
  rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod q)) D (Finset.mem_univ 0)] at whole
  exact (S.add_mem_iff_right (S.sum_mem fun i hi => hpos i (Finset.mem_erase.mp hi).1)).mp whole
end Spriet.Converse.Grid
