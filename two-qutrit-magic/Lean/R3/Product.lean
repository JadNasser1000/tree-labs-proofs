import R3.Shared

open Finset ComplexConjugate
noncomputable section
namespace R3.Magic
open Certificate

abbrev Single := F → ℂ
def weight1 (v : Single) := ∑ x, ‖v x‖^2
def tensor3 (v w : Single) : State := fun x => v x.1 * w x.2
def overlap1 (v : Single) (ab : QP) :=
  ∑ x, conj (v x) * v (x+ab.1) * ZMod.stdAddChar (x*ab.2)
def spec1 (v : Single) (ab : QP) := ‖overlap1 v ab‖^2
def purity1 (v : Single) := (∑ i, spec1 v i ^ 2) / 3

theorem tensor_energy (v w : Single) :
    energy (tensor3 v w) = weight1 v * weight1 w := by
  simp only [energy,weight1,Fintype.sum_prod_type,tensor3,norm_mul,mul_pow,← mul_sum,← sum_mul]

theorem tensor_amp (v w : Single) (a b : QP) :
    amp (tensor3 v w) a b = overlap1 v (a.1,b.1) * overlap1 w (a.2,b.2) := by
  unfold amp overlap1
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [tensor3,phase,dot,map_mul,Prod.fst_add,Prod.snd_add,AddChar.map_add_eq_mul]
  ring

theorem tensor_spec (v w : Single) (k : ℕ) :
    (∑ t, spectrum (tensor3 v w) t ^ k) =
    (∑ i, spec1 v i ^ k) * ∑ j, spec1 w j ^ k := by
  let e : Label ≃ Label := Equiv.prodProdProdComm F F F F
  rw [← Equiv.sum_comp e (fun t => spectrum (tensor3 v w) t ^ k), Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change (‖amp (tensor3 v w) (i.1,j.1) (i.2,j.2)‖ ^ 2) ^ k = _
  rw [tensor_amp, norm_mul,mul_pow,mul_pow]
  rfl

theorem tensor_purity (v w : Single) :
    purity (tensor3 v w) = purity1 v * purity1 w := by
  unfold purity purity1
  rw [tensor_spec]
  push_cast
  ring

lemma spec1_total (v : Single) (hv : weight1 v = 1) :
    ∑ i, spec1 v i = 3 := by
  have h := weyl_mass (tensor3 v v) (by rw [tensor_energy,hv,mul_one])
  have t := tensor_spec v v 1
  simp only [pow_one] at t
  rw [t] at h
  push_cast at h
  have hp : (0:ℝ) ≤ ∑ i, spec1 v i := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

lemma spec1_zero (v : Single) (hv : weight1 v = 1) : spec1 v 0 = 1 := by
  have h : overlap1 v 0 = 1 := by
    rw [← Complex.ofReal_one, ← hv]
    simp [overlap1, weight1,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  simp [spec1,h]

theorem single_lower (v : Single) (hv : weight1 v = 1) : 1/2 ≤ purity1 v := by
  have h : 0 ≤ ∑ i ∈ univ.erase (0 : QP), (spec1 v i - 1/4)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hcut := sum_erase_add (univ : Finset QP) (fun i => (spec1 v i - 1/4)^2) (mem_univ 0)
  rw [eq_sub_of_add_eq hcut] at h
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    spec1_total v hv,spec1_zero v hv,sum_const,card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul] at h
  unfold purity1
  norm_num at h
  linarith

theorem product_bound (v w : Single) (hv : weight1 v = 1) (hw : weight1 w = 1) :
    1/4 ≤ purity (tensor3 v w) := by
  rw [tensor_purity]
  nlinarith [single_lower v hv, single_lower w hw]

theorem product_not_optimal (v w : Single) (hv : weight1 v = 1) (hw : weight1 w = 1) :
    ∃ z : State, energy z = 1 ∧ purity z = 17/81 ∧
      purity z + 13/324 ≤ purity (tensor3 v w) ∧ purity z < purity (tensor3 v w) := by
  obtain ⟨z,hz,h⟩ := attain3
  exact ⟨z,hz,h,by linarith [product_bound v w hv hw],by linarith [product_bound v w hv hw]⟩

def seed (x : F) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1
def fid (x : F) : ℂ := (seed x : ℂ) / (Real.sqrt 2 : ℂ)

lemma fid_unit : weight1 fid = 1 := by
  have e : ∀ f : F → ℝ, ∑ i, f i = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  unfold weight1
  rw [e]
  simp only [fid,norm_div,Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [show seed 0 = 0 by decide,show seed 1 = 1 by decide,show seed 2 = -1 by decide]
  norm_num

lemma fid_pair (x a : F) :
    conj (fid x) * fid (x+a) =
      (((if a = 0 then (if x = 0 then 0 else 1) else
         (if x = a then -1 else 0)) : ℂ) / 2) := by
  have h : ∀ x a : F, seed x * seed (x+a) =
      if a = 0 then (if x = 0 then 0 else 1) else (if x = a then -1 else 0) := by decide
  unfold fid
  rw [map_div₀, map_intCast, Complex.conj_ofReal, div_mul_div_comm, ← sq,
      ← Complex.ofReal_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), ← Int.cast_mul,h]
  push_cast
  rfl

lemma fid_other (ab : QP) (h : ab ≠ 0) : spec1 fid ab = 1 / 4 := by
  obtain ⟨a,b⟩ := ab
  simp only [spec1, overlap1, fid_pair, div_mul_eq_mul_div, ← sum_div]
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := fun e => h (Prod.ext rfl e)
    have hh := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar 3)
    rw [if_neg hb] at hh
    have split (i : F) : (if i = 0 then (0:ℂ) else 1) * ZMod.stdAddChar (i*b) =
        ZMod.stdAddChar (i*b) - (if i = 0 then 1 else 0) := by
      split <;> simp_all
    simp only [if_true, split, sum_sub_distrib, hh]
    norm_num
  · simp only [if_neg ha,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    rw [norm_div, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe]
    norm_num

theorem fid_purity : purity1 fid = 1/2 := by
  have h := sum_erase_add (univ : Finset QP) (fun i => spec1 fid i ^ 2) (mem_univ 0)
  have he : (∑ i ∈ univ.erase (0:QP), spec1 fid i ^ 2) =
      ∑ _i ∈ univ.erase (0:QP), (1/4 : ℝ)^2 :=
    sum_congr rfl fun i hi => by rw [fid_other i (mem_erase.mp hi).1]
  unfold purity1
  rw [← h,he]
  dsimp only
  rw [spec1_zero _ fid_unit, sum_const,card_erase_of_mem (mem_univ _)]
  norm_num [Fintype.card_prod,ZMod.card,QP,Point]

theorem product_sharp : ∃ v w : Single, weight1 v = 1 ∧ weight1 w = 1 ∧
    energy (tensor3 v w) = 1 ∧ purity (tensor3 v w) = 1/4 := by
  refine ⟨fid,fid,fid_unit,fid_unit, by rw [tensor_energy,fid_unit,mul_one],?_⟩
  rw [tensor_purity,fid_purity]
  norm_num
end R3.Magic
