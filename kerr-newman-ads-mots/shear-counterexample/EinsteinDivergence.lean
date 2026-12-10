import SeedGeometry

noncomputable section
namespace Treelabs.Curvature
open Treelabs.AnalyticGerms
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000

def contract (v T : Tensor2) := Matrix.trace (v*T)
def cov2 (Γ : Index → Tensor2) (T : Tensor2) (e : Index) :=
  md e T -(Γ e).transpose*T -T*Γ e
def sectionR (R : Four) (i j : Index) : Tensor2 := Matrix.of fun a u => R u i a j
def ric (v : Tensor2) (R : Four) : Tensor2 := Matrix.of fun i j => contract v (sectionR R i j)
def scalarR (v Ric : Tensor2) := contract v Ric
def divergence (v : Tensor2) (Γ : Index → Tensor2) (T : Tensor2) (b : Index) :=
  ∑ r, ∑ z, v r z*cov2 Γ T r z b
theorem dprod (e : Index) (M N : Tensor2) :
    md e (M*N) = md e M*N+M*md e N := by
  apply Matrix.ext; intro i j
  simp only [md,coordD,Matrix.mul_apply,Matrix.add_apply,d_sum,d_mul,Finset.sum_add_distrib]
private theorem done (e : Index) : md e 1=0 := by
  apply Matrix.ext; intro i j
  change d _ ((1:Tensor2) i j) = 0
  rw [Matrix.one_apply]; split_ifs
  · exact d_scalar _ 1
  · exact d_zero _
theorem dinverse (g v : Tensor2) (Γ : Index → Tensor2)
    (gi : g*v=1) (ig : v*g=1) (met : ∀ e, md e g = (Γ e).transpose*g+g*Γ e) (e : Index) :
    md e v = -(Γ e*v+v*(Γ e).transpose) := by
  have he := congrArg (fun X => md e X) gi
  simp only [dprod,done,met] at he
  have hh := congrArg (fun X => v*X) he
  simp only [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,ig,Matrix.one_mul,Matrix.mul_zero] at hh
  have mv : v*(Γ e).transpose*g*v = v*(Γ e).transpose := by rw [Matrix.mul_assoc _ g v,gi,Matrix.mul_one]
  rw [mv] at hh
  apply eq_neg_of_add_eq_zero_left; convert hh using 1; abel

theorem cov_contract (g v : Tensor2) (Γ : Index → Tensor2)
    (gi : g*v=1) (ig : v*g=1) (met : ∀ e, md e g = (Γ e).transpose*g+g*Γ e)
    (T : Tensor2) (e : Index) : coordD e (contract v T) = contract v (cov2 Γ T e) := by
  have dt (M : Tensor2) : coordD e M.trace = (md e M).trace := by
    unfold coordD Matrix.trace; rw [d_sum]; rfl
  unfold contract cov2
  rw [dt,dprod,dinverse g v Γ gi ig met]
  simp only [Matrix.neg_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.trace_add,Matrix.trace_neg,Matrix.trace_sub]
  rw [← Matrix.mul_assoc v (Γ e).transpose T,← Matrix.mul_assoc v T (Γ e),Matrix.trace_mul_cycle v T (Γ e)]
  abel

theorem cov_entries (Γ : Index → Tensor2) (T : Tensor2) (e i j : Index) :
    cov2 Γ T e i j = coordD e (T i j) -
      ∑ k, (Γ e k i*T k j+Γ e k j*T i k) := by
  simp only [cov2,md,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_add_distrib]
  have hh : (∑ k, T i k*Γ e k j) = ∑ k, Γ e k j*T i k := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hh]; ring
private theorem cov_section (Γ : Index → Tensor2) (R : Four) (e i j : Index) :
    cov2 Γ (sectionR R i j) e = sectionR (cov4 Γ R e) i j +
      ∑ k, (Γ e k i • sectionR R k j + Γ e k j • sectionR R i k) := by
  apply Matrix.ext; intro a u
  rw [cov_entries]; simp only [sectionR,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,cov4,Finset.sum_add_distrib]
  ring

theorem covariant_ricci (g v : Tensor2) (Γ : Index → Tensor2)
    (gi : g*v=1) (ig : v*g=1) (met : ∀ e, md e g = (Γ e).transpose*g+g*Γ e)
    (R : Four) (e i j : Index) :
    cov2 Γ (ric v R) e i j = contract v (sectionR (cov4 Γ R e) i j) := by
  rw [cov_entries]; simp only [ric,Matrix.of_apply,cov_contract g v Γ gi ig met,cov_section]
  simp only [contract,Matrix.mul_add,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_sum,
    Matrix.trace_smul,smul_eq_mul]
  ring

/-- Contracted Bianchi in divergence form, derived for the Levi-Civita
connection. The two differentiations in the statement are genuine
coordinate derivatives of the curvature of the metric. -/
theorem contracted_bianchi (g v : Tensor2) (hg : g.transpose=g) (hv : v.transpose=v)
    (gi : g*v=1) (b : Index) :
    let Γ := connection g v
    let Ric := ric v (loweredR g Γ)
    2*divergence v Γ Ric b = coordD b (scalarR v Ric) := by
  let Γ := connection g v
  let R := loweredR g Γ
  let Ric := ric v R
  have ig := congrArg Matrix.transpose gi
  rw [Matrix.transpose_mul,hv,hg,Matrix.transpose_one] at ig
  have met := metric_compatible g v hg gi
  have eRic := covariant_ricci g v Γ gi ig met R
  have C := contracted_curvature g v hg hv gi b
  change 2*divergence v Γ Ric b = coordD b (contract v Ric)
  rw [cov_contract g v Γ gi ig met]
  have left : divergence v Γ Ric b = ∑ r, ∑ z, ∑ u, ∑ a,
      v r z * v u a * cov4 Γ R r u z a b := by
    unfold divergence
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro z _
    change v r z*cov2 Γ (ric v R) r z b = _
    rw [eRic]
    simp only [contract,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,sectionR,Matrix.of_apply,
      Finset.mul_sum,mul_assoc]
  rw [left]
  have right : contract v (cov2 Γ Ric b) =
      ∑ u, ∑ a, ∑ z, ∑ r, v u a*v z r*cov4 Γ R b u z a r := by
    simp only [contract,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro a _
    change v a u*cov2 Γ (ric v R) b u a = _
    rw [show v a u=v u a from congrArg (fun M : Tensor2 => M u a) hv]
    rw [eRic]
    simp only [contract,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,sectionR,Matrix.of_apply,
      Finset.mul_sum,mul_assoc]
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro r _
    obtain ⟨al,af,_,pair⟩ := lower_symmetries g v hg gi
    obtain ⟨last,first,_⟩ := covariant_symmetries Γ R al af pair
    have h : cov4 Γ R b z u r a = cov4 Γ R b u z a r := by
      rw [first b z u r a,last b u z r a,neg_neg]
    rw [h]
  rw [right]
  exact C

theorem seed_bianchi (n : Bool) (y : Treelabs.SeedCharts.I → ℝ) (b : Index) :
    let g := Treelabs.SeedGeometry.block (Treelabs.SeedGeometry.G n y)
    let v := Treelabs.SeedGeometry.block (Treelabs.SeedGeometry.V n y)
    let Γ := connection g v
    let Ric := ric v (loweredR g Γ)
    2*divergence v Γ Ric b = coordD b (scalarR v Ric) := by
  obtain ⟨hg,_,hi,hv,_⟩ := Treelabs.SeedGeometry.metric_facts n y
  exact contracted_bianchi _ _ (Treelabs.SeedGeometry.block_sym _ hg)
    (Treelabs.SeedGeometry.block_sym _ hv) (Treelabs.SeedGeometry.block_inv _ _ hi) b
end Treelabs.Curvature
