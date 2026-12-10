import SeedTransition
import CollarTransport
noncomputable section
namespace Treelabs.CollarAgreement
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedCharts Treelabs.CollarFields
open Treelabs.CollarProgram Treelabs.CollarOverlap Treelabs.InversionGerm Treelabs.GermPullback
open Treelabs.TransitionDerivative Treelabs.BackgroundOverlap Treelabs.RadialGauss
open Treelabs.LeafNaturality Treelabs.CollarTransport
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Tensor algebra on a two-dimensional leaf -/

/-- Full contraction of a contravariant with a covariant two-tensor. -/
theorem contr (j V S Vt St : Leaf) (hV : j*V*j.transpose=Vt) (hS : S=j.transpose*St*j) :
    (∑ a, ∑ b, V a b*S a b)=∑ a, ∑ b, Vt a b*St a b := by
  subst hV hS
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]; ring
theorem trace_mixed (j b M Mt : Leaf) (bj : b*j=1) (jb : j*b=1) (h : j*M=Mt*j) : M.trace=Mt.trace := by
  calc M.trace=((b*j)*M).trace := by rw [bj,Matrix.one_mul]
       _=(b*(Mt*j)).trace := by rw [Matrix.mul_assoc,h]
       _=((Mt*j)*b).trace := Matrix.trace_mul_comm _ _
       _=Mt.trace := by rw [Matrix.mul_assoc,jb,Matrix.mul_one]
theorem mixed_mul (j M N Mt Nt : Leaf) (h : j*M=Mt*j) (k : j*N=Nt*j) : j*(M*N)=(Mt*Nt)*j := by
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,k,Matrix.mul_assoc]
/-- Covariant derivative of a covector under a change of chart. -/
theorem cov_transform (j : Leaf) (Γ Ct : I → Leaf) (p pt : I → A) (dpt : I → I → A)
    (hΓ : ∀ i, j*Γ i=weighted j i Ct*j+D i j)
    (hp : ∀ b, p b=∑ a, j a b*pt a)
    (hd : ∀ i a, da i (pt a)=∑ k, j k i*dpt k a) :
    (Matrix.of (ConformalLeaf.covectorD Γ p) : Leaf)=
      j.transpose*(Matrix.of fun a b => dpt a b-∑ k, Ct a k b*pt k)*j := by
  apply Matrix.ext; intro i b
  have h0 := congrFun (congrFun (hΓ i) 0) b
  have h1 := congrFun (congrFun (hΓ i) 1) b
  simp only [weighted,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two,
    D,ConformalLeaf.jac,ConformalLeaf.D,Matrix.of_apply] at h0 h1
  simp only [ConformalLeaf.covectorD,ConformalLeaf.D,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    hp,Fin.sum_univ_two,d_add,d_mul,hd]
  linear_combination -pt 0*h0-pt 1*h1
theorem weighted_combo (j : Leaf) (i : I) (dMt Ct : I → Leaf) (Mt : Leaf) :
    weighted j i (fun c => dMt c+Ct c*Mt-Mt*Ct c)=
      weighted j i dMt+weighted j i Ct*Mt-Mt*weighted j i Ct := by
  simp only [weighted,Fin.sum_univ_two,smul_add,smul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul]; abel
/-- The covariant derivative of a mixed tensor has the Jacobian on each index. -/
theorem mixed_derivative (j : Leaf) (Γ Ct dMt : I → Leaf) (M Mt : Leaf)
    (hΓ : ∀ i, j*Γ i=weighted j i Ct*j+D i j) (hM : j*M=Mt*j)
    (hd : ∀ i, D i Mt=weighted j i dMt) (i : I) :
    j*(D i M+Γ i*M-M*Γ i)=weighted j i (fun c => dMt c+Ct c*Mt-Mt*Ct c)*j := by
  let W := weighted j i Ct
  have e1 : j*D i M=D i Mt*j+Mt*D i j-D i j*M := by
    have e := congrArg (D i) hM; rw [dMatrix_mul,dMatrix_mul] at e; rw [← e]; abel
  have e2 : j*(Γ i*M)=W*Mt*j+D i j*M := by
    rw [← Matrix.mul_assoc,hΓ,Matrix.add_mul,Matrix.mul_assoc _ j M,hM,← Matrix.mul_assoc]
  have e3 : j*(M*Γ i)=Mt*W*j+Mt*D i j := by
    rw [← Matrix.mul_assoc,hM,Matrix.mul_assoc,hΓ,Matrix.mul_add,← Matrix.mul_assoc]
  rw [weighted_combo,Matrix.mul_sub,Matrix.mul_add,e1,e2,e3,hd]
  simp only [Matrix.sub_mul,Matrix.add_mul]; abel
theorem contract_div (j b : Leaf) (jb : j*b=1) (Nt : I → Leaf) (a : I) :
    (∑ i, (b*(weighted j i Nt*j)) i a)=∑ f, j f a*∑ c, Nt c c f := by
  have h (c e : I) := congrFun (congrFun jb c) e
  have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0:I)≠1 by decide),Matrix.one_apply_ne (show (1:I)≠0 by decide)] at h00 h01 h10 h11
  simp only [weighted,Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination (Nt 0 0 0*j 0 a+Nt 0 0 1*j 1 a)*h00+(Nt 0 1 0*j 0 a+Nt 0 1 1*j 1 a)*h01+
    (Nt 1 0 0*j 0 a+Nt 1 0 1*j 1 a)*h10+(Nt 1 1 0*j 0 a+Nt 1 1 1*j 1 a)*h11
/-- Divergence of a mixed tensor is a covector. -/
theorem div_transform (j b : Leaf) (bj : b*j=1) (jb : j*b=1) (Γ Ct dMt : I → Leaf) (M Mt : Leaf)
    (hΓ : ∀ i, j*Γ i=weighted j i Ct*j+D i j) (hM : j*M=Mt*j)
    (hd : ∀ i, D i Mt=weighted j i dMt) (a : I) :
    (∑ i, (D i M+Γ i*M-M*Γ i) i a)=∑ f, j f a*∑ c, (dMt c+Ct c*Mt-Mt*Ct c) c f := by
  rw [← contract_div j b jb]
  apply Finset.sum_congr rfl; intro i _
  rw [← mixed_derivative j Γ Ct dMt M Mt hΓ hM hd i,← Matrix.mul_assoc,bj,Matrix.one_mul]

/-! ### Matrix form of the collar program -/
section
variable (u : Slot → A) (d : Coeffs A)
theorem half_eq : System.half (opsFor u)=Curvature.half := by
  change number (1/2)=Curvature.half; rw [number_eq]; simp [Curvature.half]
theorem delta_eq (a b : I) : System.delta (opsFor u) a b=(1:Leaf) a b := by
  change number (if a=b then 1 else 0)=_; split_ifs with h
  · subst b; rw [number_eq,Matrix.one_apply_eq]; rfl
  · rw [number_eq,Matrix.one_apply_ne h]; rfl
def Rm : Leaf := Matrix.of (System.raised (opsFor u) d)
def Am : Leaf := Matrix.of (System.mixedA (opsFor u) d)
def Bm : Leaf := Matrix.of (System.baseT (opsFor u) d)
def Tm : Leaf := Matrix.of (System.mixedT (opsFor u) d)
def Gf (a : I) : Leaf := Matrix.of fun k b => System.gamma (opsFor u) d k a b
theorem Rm_eq : Rm u d=u .v • (Matrix.of d.inv : Leaf) := rfl
theorem Am_eq : Am u d=(Curvature.half*u .h) • (1:Leaf)+(Matrix.of d.velocity : Leaf) := by
  apply Matrix.ext; intro i k
  simp only [Am,Matrix.of_apply,System.mixedA,half_eq,delta_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; rfl
theorem Bm_eq : Bm u d=Rm u d*(Matrix.of d.tangential : Leaf) := by
  apply Matrix.ext; intro i k
  simp only [Bm,Rm,Matrix.of_apply,System.baseT,System.sum2,Matrix.mul_apply,Fin.sum_univ_two]
theorem Tm_eq : Tm u d=Bm u d+(Curvature.half*(u .tau-(Bm u d).trace)) • (1:Leaf) := by
  apply Matrix.ext; intro i k
  simp only [Tm,Bm,Matrix.of_apply,System.mixedT,System.sum2,half_eq,delta_eq,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]; rfl
theorem pair_eq (a b : I → I → A) : System.pairTrace a b=((Matrix.of a : Leaf)*(Matrix.of b : Leaf)).trace := by
  simp only [System.pairTrace,System.sum2,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.of_apply]
theorem lap_eq : System.lapHat (opsFor u) d=
    ∑ a, ∑ b, d.inv a b*ConformalLeaf.covectorD (fun i => Matrix.of fun k l => d.conn k i l) (fun i => u (.p i)) a b := by
  simp only [System.lapHat,System.sum2,ConformalLeaf.covectorD,Fin.sum_univ_two,Matrix.of_apply]; rfl
theorem divW_eq : System.divW (opsFor u) d=
    ∑ a, ∑ b, Rm u d a b*ConformalLeaf.covectorD (Gf u d) (fun i => u (.w i)) a b := by
  simp only [System.divW,System.sum2,ConformalLeaf.covectorD,Fin.sum_univ_two,Matrix.of_apply,Rm,Gf]; rfl
theorem wNorm_eq : System.wNorm (opsFor u) d=
    ∑ a, ∑ b, Rm u d a b*(Matrix.of fun i k => u (.w i)*u (.w k) : Leaf) a b := by
  simp only [System.wNorm,System.sum2,Fin.sum_univ_two,Matrix.of_apply,Rm,mul_assoc]; rfl
theorem divT_eq (a : I) : System.divT (opsFor u) d a=
    ∑ i, (D i (Tm u d)+Gf u d i*Tm u d-Tm u d*Gf u d i) i a := by
  simp only [System.divT,System.sum2,Fin.sum_univ_two,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,
    D,ConformalLeaf.jac,ConformalLeaf.D,Matrix.of_apply,Tm,Gf]
  have e (i k : I) : (opsFor u).dx i (System.mixedT (opsFor u) d k a)=da i (System.mixedT (opsFor u) d k a) := rfl
  simp only [e]; ring
end

/-! ### Transformation of the solved fields across inversion -/
section
variable (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0)
local notation "φ" => (SeedTransition.m y hu)
local notation "μ" => (SeedTransition.matrixMap y hu)
local notation "Jc" => (J y hu)
local notation "uo" => (U (!n) (opposite y))
local notation "cn" => (candidate n y hu)
local notation "dO" => (CollarBackground.bg (!n) (opposite y))
local notation "dC" => (CollarBackground.bg n y)
local notation "G" => (CollarBackground.g n y)
local notation "V" => (CollarBackground.v n y)
local notation "GO" => (CollarBackground.g (!n) (opposite y))
local notation "VO" => (CollarBackground.v (!n) (opposite y))

theorem mm_smul (c : A) (M : Leaf) : μ (c • M)=φ c • μ M := by
  apply Matrix.ext; intro i k; exact map_mul φ c (M i k)
theorem mm_trace (M : Leaf) : (μ M).trace=φ M.trace := by
  simp only [SeedTransition.mm,Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]
theorem map_half : φ Curvature.half=Curvature.half := rfl
theorem cand_rz : cn .v*cn .z=1 := by
  have h := congrArg φ (CollarBackground.gauge (!n) (opposite y)).1
  rw [map_mul,map_one] at h; exact h
theorem cand_dz (a : I) : ConformalLeaf.D a (cn .z)=2*cn .z*cn (.p a) := by
  change da a (φ (uo .z))=2*φ (uo .z)*∑ k, Jc k a*φ (uo (.p k))
  rw [angular_chain y hu]
  simp only [(CollarBackground.gauge (!n) (opposite y)).2.1,map_mul,map_ofNat,Fin.sum_univ_two]; ring
theorem hG : G=Jcᵀ*μ GO*Jc := (prescribed_tensor_germs n y hu).1.symm
theorem hT : CollarTerms.T0 n y=Jcᵀ*μ (CollarTerms.T0 (!n) (opposite y))*Jc :=
  (prescribed_tensor_germs n y hu).2.symm
theorem R1 : Jc*Rm cn dC*Jcᵀ=μ (Rm uo dO) := by
  rw [Rm_eq,Rm_eq,mm_smul,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun X : Leaf => cn .v • X) (SeedTransition.inverse_metric y hu n)
theorem A1 : Jc*Am cn dC=μ (Am uo dO)*Jc := by
  rw [Am_eq,Am_eq,map_add,mm_smul,map_one,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,map_mul,map_half]
  exact congrArg (fun X : Leaf => (Curvature.half*cn .h) • Jc+X) (SeedTransition.velocity_transition y hu n)
theorem B1 : Jc*Bm cn dC=μ (Bm uo dO)*Jc := by
  rw [Bm_eq,Bm_eq,map_mul,← R1 n y hu]
  conv_lhs => rw [show (Matrix.of (dC).tangential : Leaf)=_ from hT n y hu]
  simp only [Matrix.mul_assoc]
theorem trB : (Bm cn dC).trace=φ (Bm uo dO).trace :=
  (trace_mixed Jc _ _ _ (SeedTransition.inverse_j y hu n).1 (SeedTransition.inverse_j y hu n).2 (B1 n y hu)).trans (mm_trace y hu _)
theorem T1 : Jc*Tm cn dC=μ (Tm uo dO)*Jc := by
  rw [Tm_eq,Tm_eq,map_add,mm_smul,map_one,Matrix.mul_add,Matrix.add_mul,B1,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,trB,map_mul,map_sub,map_half]; rfl
include n in
theorem pair_map (M N M' N' : Leaf) (hM : Jc*M=μ M'*Jc) (hN : Jc*N=μ N'*Jc) :
    φ (M'*N').trace=(M*N).trace := by
  rw [← mm_trace,map_mul]
  exact (trace_mixed Jc _ _ _ (SeedTransition.inverse_j y hu n).1 (SeedTransition.inverse_j y hu n).2
    (mixed_mul _ _ _ _ _ hM hN)).symm
omit hu in
/-- The connection in the program is the Levi-Civita connection of the rescaled leaf metric. -/
theorem conn_form (u : Slot → A) (rz : u .v*u .z=1) (dz : ∀ a, ConformalLeaf.D a (u .z)=2*u .z*u (.p a)) (a : I) :
    Gf u dC a=leafConn (u .z • G) (u .v • V) a := by
  apply Matrix.ext; intro k b
  have h := ConformalLeaf.scaled_connection G V (u .z) (u .v) (fun j => u (.p j)) rz
    (CollarBackground.base_facts n y).2.2.2 dz
  rw [← CollarBackground.background_connection] at h
  rw [h]
  simp only [Gf,System.gamma,delta_eq,Matrix.one_apply,ite_mul,one_mul,zero_mul,ConformalLeaf.aug,
    ConformalLeaf.up,Matrix.mulVec,dotProduct,Fin.sum_univ_two,System.sum2,Matrix.of_apply]; rfl
theorem Gf_transition (i : I) :
    Jc*Gf cn dC i=weighted Jc i (fun a => μ (Gf uo dO a))*Jc+D i Jc := by
  obtain ⟨gs,_,gv,_⟩ := CollarBackground.base_facts (!n) (opposite y)
  obtain ⟨qs,_,_,wq⟩ := CollarBackground.base_facts n y
  obtain ⟨rzO,dzO,_⟩ := CollarBackground.gauge (!n) (opposite y)
  have zr : uo .z*uo .v=1 := (mul_comm _ _).trans rzO
  have hq : cn .z • G=pull y hu (uo .z • GO) := by
    change _=Jcᵀ*μ (uo .z • GO)*Jc
    rw [mm_smul,Matrix.mul_smul,Matrix.smul_mul,← hG]; rfl
  have h := connection_transition y hu (uo .z • GO) (uo .v • VO) (cn .z • G) (cn .v • V) hq
    (by rw [Matrix.transpose_smul,gs]) (by rw [Matrix.transpose_smul,qs])
    (by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,zr,one_smul,gv])
    (by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,cand_rz,one_smul,wq]) i
  rw [conn_form n y cn (cand_rz n y hu) (cand_dz n y hu)]
  simp only [conn_form (!n) (opposite y) uo rzO dzO]
  exact h
theorem lap_map : φ (System.lapHat (opsFor uo) dO)=System.lapHat (opsFor cn) dC := by
  rw [lap_eq,lap_eq]
  let pt := fun a => φ (uo (.p a))
  let dpt := fun k a => φ (da k (uo (.p a)))
  let Ct := fun a => μ (CollarBackground.gamma (!n) (opposite y) a)
  have cv := cov_transform Jc (CollarBackground.gamma n y) Ct (fun i => cn (.p i)) pt dpt
    (SeedTransition.gamma_transition y hu n) (fun _ => rfl) (fun i a => angular_chain y hu _ i)
  have key := contr Jc V _ (μ VO) _ (SeedTransition.inverse_metric y hu n) cv
  refine Eq.trans ?_ key.symm
  simp only [map_sum,map_mul,map_sub,ConformalLeaf.covectorD,ConformalLeaf.D,Matrix.of_apply]; rfl
theorem divW_map : φ (System.divW (opsFor uo) dO)=System.divW (opsFor cn) dC := by
  rw [divW_eq,divW_eq]
  let pt := fun a => φ (uo (.w a))
  let dpt := fun k a => φ (da k (uo (.w a)))
  let Ct := fun a => μ (Gf uo dO a)
  have cv := cov_transform Jc (Gf cn dC) Ct (fun i => cn (.w i)) pt dpt
    (Gf_transition n y hu) (fun _ => rfl) (fun i a => angular_chain y hu _ i)
  have key := contr Jc (Rm cn dC) _ (μ (Rm uo dO)) _ (R1 n y hu) cv
  refine Eq.trans ?_ key.symm
  simp only [map_sum,map_mul,map_sub,ConformalLeaf.covectorD,ConformalLeaf.D,Matrix.of_apply]; rfl
theorem wNorm_map : φ (System.wNorm (opsFor uo) dO)=System.wNorm (opsFor cn) dC := by
  rw [wNorm_eq,wNorm_eq]
  let wt := fun a => φ (uo (.w a))
  have hS : (Matrix.of fun i k => cn (.w i)*cn (.w k) : Leaf)=
      Jcᵀ*(Matrix.of fun a b => wt a*wt b)*Jc := by
    apply Matrix.ext; intro i k
    change (∑ a, Jc a i*wt a)*(∑ a, Jc a k*wt a)=_
    simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]; ring
  have key := contr Jc (Rm cn dC) _ (μ (Rm uo dO)) _ (R1 n y hu) hS
  refine Eq.trans ?_ key.symm
  simp only [map_sum,map_mul,Matrix.of_apply]; rfl
theorem divT_map (a : I) :
    System.divT (opsFor cn) dC a=∑ f, Jc f a*φ (System.divT (opsFor uo) dO f) := by
  rw [divT_eq,div_transform Jc _ (SeedTransition.inverse_j y hu n).1 (SeedTransition.inverse_j y hu n).2
    (Gf cn dC) (fun c => μ (Gf uo dO c)) (fun c => μ (D c (Tm uo dO))) (Tm cn dC) (μ (Tm uo dO))
    (Gf_transition n y hu) (T1 n y hu) (fun i => dMatrix_pull y hu (Tm uo dO) i) a]
  apply Finset.sum_congr rfl; intro f _
  rw [divT_eq,map_sum]; congr 1
  apply Finset.sum_congr rfl; intro c _
  rw [← map_mul,← map_mul,← map_add,← map_sub]; rfl

theorem native_step (i : Slot) :
    dr (φ (uo i))=φ (System.rhs (opsFor uo) dO i) :=
  (transverse y hu (uo i)).2.trans (congrArg φ (collar_equations (!n) (opposite y) i))
theorem num_map (c : ℝ) : φ ((opsFor uo).num c)=(opsFor cn).num c := by
  change φ (number c)=number c; rw [number_eq]; rfl
theorem half_map : φ (System.half (opsFor uo))=System.half (opsFor cn) := num_map n y hu _
theorem equation_h : Equation n y cn .h := by
  have vv : φ ((opsFor uo).var .v)=(opsFor cn).var .v := rfl
  have vh : φ ((opsFor uo).var .h)=(opsFor cn).var .h := rfl
  have vt : φ ((opsFor uo).var .tau)=(opsFor cn).var .tau := rfl
  have ve : φ ((opsFor uo).var .e)=(opsFor cn).var .e := rfl
  have vb : φ ((opsFor uo).var .b)=(opsFor cn).var .b := rfl
  have sc : φ (dO).scalar=(dC).scalar := (SeedTransition.scalar_transition y hu n).symm
  have c3 (n : Bool) (y : I → ℝ) : (CollarBackground.bg n y).cosmological= -3 := rfl
  have cs : (dO).cosmological=(dC).cosmological := (c3 _ _).trans (c3 _ _).symm
  have aa : φ (System.pairTrace (System.mixedA (opsFor uo) dO) (System.mixedA (opsFor uo) dO))=
      System.pairTrace (System.mixedA (opsFor cn) dC) (System.mixedA (opsFor cn) dC) := by
    rw [pair_eq,pair_eq]; exact pair_map n y hu _ _ _ _ (A1 n y hu) (A1 n y hu)
  have tt : φ (System.pairTrace (System.mixedT (opsFor uo) dO) (System.mixedT (opsFor uo) dO))=
      System.pairTrace (System.mixedT (opsFor cn) dC) (System.mixedT (opsFor cn) dC) := by
    rw [pair_eq,pair_eq]; exact pair_map n y hu _ _ _ _ (T1 n y hu) (T1 n y hu)
  change dr (φ (uo .h))=_
  rw [native_step]
  simp only [System.rhs,map_mul,map_sub,map_add,half_map,num_map,vv,vh,vt,ve,vb,sc,aa,tt,
    lap_map,wNorm_map,cs]
theorem equation_tau : Equation n y cn .tau := by
  have at' : φ (System.pairTrace (System.mixedA (opsFor uo) dO) (System.mixedT (opsFor uo) dO))=
      System.pairTrace (System.mixedA (opsFor cn) dC) (System.mixedT (opsFor cn) dC) := by
    rw [pair_eq,pair_eq]; exact pair_map n y hu _ _ _ _ (A1 n y hu) (T1 n y hu)
  change dr (φ (uo .tau))=_
  rw [native_step]
  simp only [System.rhs,map_sub,at',divW_map]
theorem equation_w (i : I) : Equation n y cn (.w i) := by
  change d (sp 0) (∑ k, Jc k i*φ (uo (.w k)))=
    da i (φ (uo .tau))-System.divT (opsFor cn) dC i-φ (uo .h)*∑ k, Jc k i*φ (uo (.w k))
  have p (k : I) : d (sp 0) (φ (uo (.w k)))=
      φ (da k (uo .tau))-φ (System.divT (opsFor uo) dO k)-φ (uo .h)*φ (uo (.w k)) := by
    rw [show d (sp 0) (φ (uo (.w k)))=_ from native_step n y hu (.w k)]
    simp only [System.rhs,map_sub,map_mul]; rfl
  have jr (k : I) : d (sp 0) (Jc k i)=0 := jac_radial y hu k i
  rw [divT_map,show da i (φ (uo .tau))=_ from angular_chain y hu (uo .tau) i]
  simp only [Fin.sum_univ_two,d_add,d_mul,jr,p,zero_mul,zero_add]; ring

/-- The opposite chart's solved collar fields, pulled back by the actual
transition map with the tensor law on each index, coincide with the solved
fields of the current chart as germs in all four collar and time coordinates.
No transport equation is assumed. -/
theorem collar_agreement : candidate n y hu=U n y :=
  (collar_agreement_iff n y hu).mpr ⟨equation_h n y hu,equation_tau n y hu,equation_w n y hu⟩
end
end Treelabs.CollarAgreement
