import CuspTestedPeriod
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.ZMod.Basic

namespace ModularTwelve
open Real Set Finset Chebyshev Nat

/-- Reduced cusp numerators p/q in the manuscript's chosen half interval. -/
def reducedCusps (Q : ℕ) : Finset (ℕ × ℕ) :=
  (((range (Q+1)).product (range (Q+1))).filter fun x => 2≤x.2 ∧ 0<x.1 ∧ 2*x.1≤x.2 ∧ x.1.Coprime x.2)

theorem mem_reduced_cusps {Q p q : ℕ} : (p,q)∈reducedCusps Q ↔ 2≤q ∧ q≤Q ∧ 0<p ∧ 2*p≤q ∧ p.Coprime q := by
  simp only [reducedCusps,Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range]
  grind

private def canonical {q : ℕ} (u : (ZMod q)ˣ) := min (u:ZMod q).val (-(u:ZMod q)).val

private theorem canonical_spec {q : ℕ} (h : 2≤q) (u : (ZMod q)ˣ) :
    0<canonical u ∧ 2*canonical u≤q ∧ (canonical u).Coprime q := by
  let : NeZero q := ⟨by omega⟩
  let : Fact (1<q) := ⟨by omega⟩
  have nu := u.ne_zero
  have neg := neg_ne_zero.mpr nu
  have zero := (ZMod.val_eq_zero (u:ZMod q)).not.mpr nu
  have pos := Nat.pos_of_ne_zero zero
  have v := ZMod.val_lt (u:ZMod q)
  have comp : (-(u:ZMod q)).val=q-(u:ZMod q).val := by simp [ZMod.neg_val,nu]
  have first : 0<canonical u ∧ 2*canonical u≤q := by unfold canonical; rw [comp]; omega
  refine ⟨first.1,first.2,?_⟩
  unfold canonical
  rcases le_total (u:ZMod q).val (-(u:ZMod q)).val with l|l
  · rw [min_eq_left l]; exact ZMod.val_coe_unit_coprime u
  · rw [min_eq_right l]; exact ZMod.val_coe_unit_coprime (-u)

private theorem canonical_lift {q : ℕ} (h : 2≤q) (u : (ZMod q)ˣ) :
    ZMod.unitOfCoprime (canonical u) (canonical_spec h u).2.2=u ∨
    ZMod.unitOfCoprime (canonical u) (canonical_spec h u).2.2= -u := by
  let : NeZero q := ⟨by omega⟩
  rcases le_total (u:ZMod q).val (-(u:ZMod q)).val with l|l
  · left; apply Units.ext; simp [canonical,min_eq_left l]
  · right; apply Units.ext; simp [canonical,min_eq_right l]

private theorem canonical_of_numerator {p q : ℕ} (h : 2≤q) (hp : 0<p) (half : 2*p≤q) (co : p.Coprime q) :
    canonical (ZMod.unitOfCoprime p co)=p := by
  let : NeZero q := ⟨by omega⟩
  have small : p<q := by omega
  have val := ZMod.val_natCast_of_lt small
  have ne : (p:ZMod q)≠0 := by intro t; rw [t] at val; simp at val; omega
  simp only [canonical,ZMod.coe_unitOfCoprime,ZMod.neg_val,ne,ite_false,val]
  omega

def inverseNumerator (p q : ℕ) := if co : p.Coprime q then canonical (ZMod.unitOfCoprime p co)⁻¹ else 0

theorem inverse_numerator_spec {p q : ℕ} (h : 2≤q) (hp : 0<p) (half : 2*p≤q) (co : p.Coprime q) :
    let i := inverseNumerator p q
    0 < i ∧ 2*i≤q ∧ i.Coprime q ∧ inverseNumerator i q=p ∧
    ((p:ZMod q)*(i:ZMod q)=1 ∨ (p:ZMod q)*(i:ZMod q)= -1) := by
  let u := ZMod.unitOfCoprime p co
  let j := canonical u⁻¹
  have s := canonical_spec h u⁻¹
  have eq : inverseNumerator p q=j := by unfold inverseNumerator; rw [dite_eq_left co]
  dsimp only
  rw [eq]
  refine ⟨s.1,s.2.1,s.2.2,?_,?_⟩
  · rw [inverseNumerator,dite_eq_left s.2.2]
    rcases canonical_lift h u⁻¹ with b|b
    · rw [b,inv_inv]; exact canonical_of_numerator h hp half co
    · rw [b]
      have e : (-u⁻¹)⁻¹= -u := by apply inv_eq_of_mul_eq_one_right; simp
      rw [e]
      simpa [canonical,min_comm,u] using canonical_of_numerator h hp half co
  · have b := canonical_lift h u⁻¹
    rcases b with b|b
    · left
      have eq := congrArg (fun v : (ZMod q)ˣ => (v:ZMod q)) b
      change (p:ZMod q)*(j:ZMod q)=1
      rw [←ZMod.coe_unitOfCoprime p co,show (j:ZMod q)=(↑u⁻¹:ZMod q) by simpa only [ZMod.coe_unitOfCoprime] using eq]
      exact u.mul_inv
    · right
      have eq := congrArg (fun v : (ZMod q)ˣ => (v:ZMod q)) b
      change (p:ZMod q)*(j:ZMod q)= -1
      rw [←ZMod.coe_unitOfCoprime p co,show (j:ZMod q)= -(↑u⁻¹:ZMod q) by simpa only [ZMod.coe_unitOfCoprime,Units.val_neg] using eq,mul_neg,u.mul_inv]

def cuspFrequency (L : ℕ) (v : ℕ × ℕ) := v.1*(L/v.2)

private theorem period_div {Q p q : ℕ} (h : (p,q)∈reducedCusps Q) : q∣lcmUpto Q :=
  Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨by linarith only [(mem_reduced_cusps.mp h).1],(mem_reduced_cusps.mp h).2.1⟩)

private theorem frequency_mul {Q p q : ℕ} (h : (p,q)∈reducedCusps Q) :
    cuspFrequency (lcmUpto Q) (p,q)*q=p*lcmUpto Q := by
  unfold cuspFrequency; rw [mul_assoc,Nat.div_mul_cancel (period_div h)]

theorem cusp_frequency_injective (Q : ℕ) :
    Set.InjOn (cuspFrequency (lcmUpto Q)) (reducedCusps Q : Set (ℕ × ℕ)) := by
  rintro ⟨p,q⟩ h ⟨s,v⟩ h' eq
  have H := mem_reduced_cusps.mp h
  have H' := mem_reduced_cusps.mp h'
  let L := lcmUpto Q
  let k := cuspFrequency L (p,q)
  have lp := lcmUpto_pos Q
  have a : k*q=p*L := frequency_mul h
  have b : k*v=s*L := by dsimp only [k,L]; rw [eq]; exact frequency_mul h'
  have cross : p*v=s*q := by
    apply Nat.eq_of_mul_eq_mul_right lp
    calc
      p*v*L=(k*q)*v := by rw [a]; ring
      _=(k*v)*q := by ring
      _=s*q*L := by rw [b]; ring
  have qv : q∣v := H.2.2.2.2.symm.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left q s)
  have vq : v∣q := H'.2.2.2.2.symm.dvd_of_dvd_mul_left (cross.symm ▸ dvd_mul_left v p)
  have same := Nat.dvd_antisymm qv vq
  subst v
  have pn := Nat.eq_of_mul_eq_mul_right (by omega : 0<q) cross
  exact Prod.ext pn rfl

noncomputable def decodeCusp (Q k : ℕ) : ℕ × ℕ :=
  if h : ∃ v∈reducedCusps Q,cuspFrequency (lcmUpto Q) v=k then h.choose else (0,1)

theorem decode_frequency {Q : ℕ} {v : ℕ × ℕ} (h : v∈reducedCusps Q) :
    decodeCusp Q (cuspFrequency (lcmUpto Q) v)=v := by
  have e : ∃ z∈reducedCusps Q,cuspFrequency (lcmUpto Q) z=cuspFrequency (lcmUpto Q) v := ⟨v,h,rfl⟩
  rw [decodeCusp,dite_eq_left e]
  exact cusp_frequency_injective Q e.choose_spec.1 h e.choose_spec.2

/-- The actual full family of all reduced numerators through Q and their inverse modulo sign. -/
noncomputable def fullRationalLattice (Q : ℕ) : CuspLattice where
  Q := Q
  L := lcmUpto Q
  S := (reducedCusps Q).image (cuspFrequency (lcmUpto Q))
  q := fun k => (decodeCusp Q k).2
  dual := fun k => let v := decodeCusp Q k
                   cuspFrequency (lcmUpto Q) (inverseNumerator v.1 v.2,v.2)
  period_pos := lcmUpto_pos _
  period := fun j hp hj => Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hp,hj⟩)
  frequencies := by
    intro k hk
    obtain ⟨⟨p,q⟩,h,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨q2,_,hp,half,_⟩ := mem_reduced_cusps.mp h
    have div := period_div h
    have lq : 0<lcmUpto Q/q := Nat.div_pos (Nat.le_of_dvd (lcmUpto_pos _) div) (by omega)
    refine ⟨Nat.mul_pos hp lq,?_⟩
    change 2*(p*(lcmUpto Q/q))≤lcmUpto Q
    calc
      _=(2*p)*(lcmUpto Q/q) := by ring
      _≤q*(lcmUpto Q/q) := Nat.mul_le_mul_right _ half
      _=_ := Nat.mul_div_cancel' div
  denominators := by
    rintro k hk
    obtain ⟨⟨p,q⟩,h,rfl⟩ := Finset.mem_image.mp hk
    rw [decode_frequency h]
    exact ⟨(mem_reduced_cusps.mp h).1,(mem_reduced_cusps.mp h).2.1⟩
  pairing := by
    rintro k hk
    obtain ⟨⟨p,q⟩,h,rfl⟩ := Finset.mem_image.mp hk
    simp only [decode_frequency h]
    obtain ⟨hq,maxq,hp,half,co⟩ := mem_reduced_cusps.mp h
    obtain ⟨jp,jh,jc,inv,_⟩ := inverse_numerator_spec hq hp half co
    have hd := mem_reduced_cusps.mpr ⟨hq,maxq,jp,jh,jc⟩
    exact ⟨Finset.mem_image.mpr ⟨_,hd,rfl⟩,by simp [decode_frequency hd,inv],by simp [decode_frequency hd]⟩

theorem rational_cusp_angle {Q p q : ℕ} (h : (p,q)∈reducedCusps Q) :
    2*π*(cuspFrequency (lcmUpto Q) (p,q):ℝ)/(lcmUpto Q)=2*π*p/q := by
  have eq : (cuspFrequency (lcmUpto Q) (p,q):ℝ)*q=(p:ℝ)*lcmUpto Q := by exact_mod_cast frequency_mul h
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by have := (mem_reduced_cusps.mp h).1; omega)
  have lp : (0:ℝ)<lcmUpto Q := by exact_mod_cast lcmUpto_pos Q
  apply (div_eq_div_iff lp.ne' qp.ne').2
  linear_combination (2*π)*eq
end ModularTwelve

