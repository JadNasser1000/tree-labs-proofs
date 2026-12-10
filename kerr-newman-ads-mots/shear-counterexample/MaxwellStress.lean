import MaxwellCovariant

noncomputable section
namespace Treelabs.MaxwellStress
open Treelabs.AnalyticGerms Treelabs.Curvature Treelabs.SeedGeometry Treelabs.SeedCharts
open Treelabs.SpatialEinstein Treelabs.MaxwellCovariant
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000

def gram (v F : Tensor2) := F*v*F.transpose
def stress (g v F : Tensor2) := (2:A) • gram v F - (half*contract v (gram v F)) • g

private theorem gram_eq (v F : Tensor2) (i j : Index) : gram v F i j=pair v F i j := by
  simp only [gram,pair,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

theorem stress_eq (g v F : Tensor2) (hv : v.transpose=v) (i j : Index) :
    stress g v F i j=source g v F i j := by
  have hn : contract v (gram v F)=normF v F := by
    simp only [contract,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,gram_eq,normF]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [show v b a=v a b from congrArg (fun M : Tensor2 => M a b) hv]
  simp only [stress,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hn,gram_eq,source]; ring

private theorem cov_gram (g v F : Tensor2) (Γ : Index → Tensor2)
    (gi : g*v=1) (ig : v*g=1) (met : ∀ e, md e g=(Γ e).transpose*g+g*Γ e) (e : Index) :
    cov2 Γ (gram v F) e = cov2 Γ F e*v*F.transpose+F*v*(cov2 Γ F e).transpose := by
  have trans : md e F.transpose = (md e F).transpose := rfl
  simp only [gram,cov2,dprod,dinverse g v Γ gi ig met,trans,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_transpose]
  noncomm_ring

private theorem dsmul (w : A) (M : Tensor2) (e : Index) :
    md e (w • M) = coordD e w • M + w • md e M := by
  apply Matrix.ext; intro i j; exact d_mul _ _ _
private theorem cov_smul (Γ : Index → Tensor2) (w : A) (M : Tensor2) (e : Index) :
    cov2 Γ (w • M) e = coordD e w • M + w • cov2 Γ M e := by
  simp only [cov2,dsmul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]; abel
private theorem cov_sub (Γ : Index → Tensor2) (M N : Tensor2) (e : Index) :
    cov2 Γ (M-N) e=cov2 Γ M e-cov2 Γ N e := by
  have hh : md e (M-N)=md e M-md e N := by apply Matrix.ext; intro i j; exact d_sub _ _ _
  simp only [cov2,hh,Matrix.mul_sub,Matrix.sub_mul]; abel

private def pairing (U C : Tensor2) := ∑ a, ∑ c, U a c*C a c
private theorem tr_pair (U C : Tensor2) : (U*C.transpose).trace=pairing U C := rfl

private theorem norm_derivative (g v F : Tensor2) (Γ : Index → Tensor2)
    (hv : v.transpose=v) (gi : g*v=1) (ig : v*g=1)
    (met : ∀ e, md e g=(Γ e).transpose*g+g*Γ e) (e : Index) :
    coordD e (contract v (gram v F)) = 2*pairing (v*F*v) (cov2 Γ F e) := by
  let C := cov2 Γ F e
  rw [cov_contract g v Γ gi ig met,cov_gram g v F Γ gi ig met]
  change (v*(C*v*F.transpose+F*v*C.transpose)).trace = _
  have t : (v*(C*v*F.transpose)).trace=(v*(F*v*C.transpose)).trace := by
    rw [← Matrix.trace_transpose (v*(C*v*F.transpose))]
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hv]
    rw [Matrix.trace_mul_comm (F*(v*C.transpose)) v]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add,Matrix.trace_add,t]
  simp only [← Matrix.mul_assoc,tr_pair,two_mul,C]

private theorem product_div (v F : Tensor2) (C : Index → Tensor2)
    (h : ∀ b, (∑ a, ∑ c, v a c*C a c b)=0) (j : Index) :
    (∑ a, ∑ c, v a c*((C a*v*F.transpose+F*v*(C a).transpose) c j)) =
      ∑ a, ∑ k, (v*F*v) a k*C a j k := by
  have h1 (a c) : (C a*v*F.transpose) c j =
      ∑ b, C a c b*(v*F.transpose) b j := by rw [Matrix.mul_assoc]; rfl
  have left : (∑ a, ∑ c, v a c*(C a*v*F.transpose) c j)=0 := by
    simp only [h1,Finset.mul_sum]
    calc
      _ = ∑ b, ∑ a, ∑ c, v a c*(C a c b*(v*F.transpose) b j) := by
        conv_lhs => enter [2,a]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      _ = ∑ b, (∑ a, ∑ c, v a c*C a c b)*(v*F.transpose) b j := by
        simp only [Finset.sum_mul,mul_assoc]
      _ = 0 := by simp [h]
  simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib,left,zero_add]
  apply Finset.sum_congr rfl; intro a _
  let L := F*v
  change (∑ c, v a c*(L*(C a).transpose) c j) = ∑ k, ((v*F*v) a k)*C a j k
  rw [Matrix.mul_assoc v F v]
  change (∑ c, v a c*(L*(C a).transpose) c j) = ∑ k, ((v*L) a k)*C a j k
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro c _
  ring

private theorem cyclic_contract (U : Tensor2) (C : Index → Tensor2) (hs : U.transpose= -U)
    (alt : ∀ e a b, C e b a= -C e a b)
    (cc : ∀ a b c, C a b c+C b c a+C c a b=0) (j : Index) :
    2*(∑ a, ∑ k, U a k*C a j k)=pairing U (C j) := by
  let B := ∑ a, ∑ k, U a k*C a j k
  have h : (∑ a, ∑ k, U a k*C k a j)=B := by
    rw [Finset.sum_comm]; unfold B
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro k _
    rw [show U k a= -U a k from congrArg (fun M : Tensor2 => M a k) hs,alt a j k,neg_mul_neg]
  have sum : B + (∑ a, ∑ k, U a k*C k a j)=pairing U (C j) := by
    unfold B pairing
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _
    have c := cc a j k
    rw [alt j a k] at c
    linear_combination (U a k)*c
  rw [h] at sum
  exact (two_mul B).trans sum

private theorem gradient_metric (g v : Tensor2) (ig : v*g=1) (w : Index → A) (b : Index) :
    (∑ a, ∑ c, v a c*(w a*g c b))=w b := by
  have h (a) : (∑ c, v a c*(w a*g c b))=w a*(v*g) a b := by
    simp only [Matrix.mul_apply,Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
  simp only [h,ig,Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Maxwell stress conservation for the actual source tensor of the seed. -/
theorem seed_stress_conserved (n : Bool) (y : I → ℝ) (b : Index) :
    let g := block (G n y)
    let v := block (V n y)
    let F := form (state n y)
    divergence v (connection g v) (stress g v F) b=0 := by
  let g := block (G n y)
  let v := block (V n y)
  let F := form (state n y)
  let Γ := connection g v
  let C := cov2 Γ F
  let U := v*F*v
  let P := gram v F
  let N := contract v P
  obtain ⟨hG,_,hI,hV,hJ⟩ := metric_facts n y
  have hg : g.transpose=g := block_sym _ hG
  have hv : v.transpose=v := block_sym _ hV
  have gi : g*v=1 := block_inv _ _ hI
  have ig : v*g=1 := block_inv _ _ hJ
  have met := metric_compatible g v hg gi
  have hF : F.transpose= -F := MaxwellField.seed_form_skew n y
  have hU : U.transpose= -U := by simp only [U,Matrix.transpose_mul,hv,hF,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  obtain ⟨df,cc⟩ := seed_covariant_maxwell n y
  have alt (e a b) : C e b a= -C e a b := by
    have hh : (md e F).transpose= -md e F := by apply Matrix.ext; intro i j; exact (congrArg (d (coordinate e))
      (show F j i= -F i j from congrArg (fun M : Tensor2 => M i j) hF)).trans (d_neg ..)
    have t : (C e).transpose= -C e := by
      simp only [C,cov2,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,hF,
        Matrix.neg_mul,Matrix.mul_neg,hh]; abel
    exact congrArg (fun M : Tensor2 => M a b) t
  have half1 : half+half=1 := by change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
  have cov (e : Index) : cov2 Γ (stress g v F) e =
      (2:A) • cov2 Γ P e - (half*coordD e N) • g := by
    have zero : cov2 Γ g e=0 := by unfold cov2; rw [met]; abel
    have dh : coordD e half = 0 := d_scalar _ _
    have two : coordD e 2 = 0 := d_scalar _ 2
    have ddN : coordD e (half*N) = half*coordD e N := by
      unfold coordD; rw [d_mul,show d (coordinate e) half=0 from dh,zero_mul,zero_add]
    change cov2 Γ ((2:A) • P - (half*N) • g) e = _
    rw [cov_sub,cov_smul,cov_smul,two,zero_smul,zero_add,ddN,zero,smul_zero,add_zero]
  have dp : divergence v Γ P b=∑ a, ∑ k, U a k*C a b k := by
    unfold divergence
    simp only [P,cov_gram g v F Γ gi ig met]
    exact product_div v F C df b
  have dd : divergence v Γ (stress g v F) b=2*divergence v Γ P b-half*coordD b N := by
    unfold divergence
    simp only [cov,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    have p (a c) : v a c*(2*cov2 Γ P a c b)=2*(v a c*cov2 Γ P a c b) := by ring
    have q (a c) : v a c*(half*coordD a N*g c b)=half*(v a c*(coordD a N*g c b)) := by ring
    simp only [p,q,← Finset.mul_sum,gradient_metric g v ig (fun a => coordD a N)]
  change divergence v Γ (stress g v F) b=0
  rw [dd,dp,cyclic_contract U C hU alt cc b,show coordD b N=2*pairing U (C b) from
    norm_derivative g v F Γ hv gi ig met b]
  linear_combination -(pairing U (C b))*half1
end Treelabs.MaxwellStress
