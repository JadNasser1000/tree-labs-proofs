import TimeCandidate
import TimeMatrix
noncomputable section
namespace Treelabs.TimeEquations
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.GaussianRicci Treelabs.MaxwellEvolution Treelabs.SpatialNaturality
open Treelabs.TimeForms Treelabs.TimeMatrix Treelabs.TimeCandidate
open scoped Matrix BigOperators
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

/-! Tensorial transport of a solution of the reduced Gaussian-time system
along a time-independent change of the three spatial coordinates. -/

/-- The transformed fields: covariant metric, second form and magnetic
two-form, contravariant inverse metric, densitized electric vector, and the
two scalar densities. -/
def transport (φ : A →+* A) (H P : Spatial) (σ σi : A) (u : Slot → A) : Slot → A
  | .metric i j => (Hᵀ*(Gm u).map φ*H) i j
  | .inv i j => (P*(Vm u).map φ*Pᵀ) i j
  | .second i j => (Hᵀ*(Km u).map φ*H) i j
  | .spatial a i j => d (sp a) ((Hᵀ*(Gm u).map φ*H) i j)
  | .magnetic i j => (Hᵀ*(Fm u).map φ*H) i j
  | .electric i => σ*(P *ᵥ fun c => φ (u (.electric c))) i
  | .volume => σ*φ (u .volume)
  | .invVolume => σi*φ (u .invVolume)

/-- A time-independent change of spatial chart with its density weight. -/
structure Frame (φ : A →+* A) (H P : Spatial) (σ σi : A) : Prop extends Change φ H P where
  tH : Dt H=0
  tP : Dt P=0
  tφ : ∀ x, d dt (φ x)=φ (d dt x)
  sc : ∀ c, φ (scalar c)=scalar c
  unit : σ*σi=1
  tσ : d dt σ=0
  piola : ∀ b, (∑ a, d (sp a) (σ*P a b))=0

/-- A solution of the reduced system together with its algebraic identities. -/
structure Solution (u : Slot → A) : Prop where
  eq : ∀ s, d dt (u s)=germEval u (EinsteinEvolution.rhs (-3) s)
  gs : (Gm u)ᵀ=Gm u
  ks : (Km u)ᵀ=Km u
  vs : (Vm u)ᵀ=Vm u
  gv : Gm u*Vm u=1
  vg : Vm u*Gm u=1
  jet : ∀ a i j, u (.spatial a i j)=d (sp a) (u (.metric i j))
  fs : (Fm u)ᵀ= -Fm u
  rs : ∀ i j, spatialRic (spatialConn (Gm u) (Vm u)) i j=spatialRic (spatialConn (Gm u) (Vm u)) j i

theorem half_two : (2:A)*Curvature.half=1 := by
  rw [two_mul]; change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
theorem skew_sym (S : Spatial) (hS : Sᵀ= -S) (W : Axis → Axis → A) (hW : ∀ a f, W a f=W f a) :
    (∑ a, ∑ f, S a f*W a f)=0 := by
  have sw (a f : Axis) : S f a= -S a f := congrFun (congrFun hS a) f
  have e : (∑ a, ∑ f, S a f*W a f)= -(∑ a, ∑ f, S a f*W a f) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro f _
    rw [sw,hW f a]; ring
  linear_combination Curvature.half*e-(∑ a, ∑ f, S a f*W a f)*half_two
theorem map_smulM (φ : A →+* A) (c : A) (M : Spatial) : (c • M).map φ=φ c • M.map φ := by
  apply Matrix.ext; intro i j; exact map_mul φ _ _
theorem map_ctr (φ : A →+* A) (M N : Spatial) : φ (ctr M N)=ctr (M.map φ) (N.map φ) := by
  simp only [ctr,map_sum,map_mul,Matrix.map_apply]
theorem map_vec (φ : A →+* A) (w z : Axis → A) :
    (Matrix.vecMulVec w z).map φ=Matrix.vecMulVec (fun c => φ (w c)) (fun c => φ (z c)) := by
  apply Matrix.ext; intro i j; simp only [Matrix.map_apply,Matrix.vecMulVec_apply,map_mul]
theorem cov_vec (H : Spatial) (w z : Axis → A) :
    Matrix.vecMulVec (Hᵀ *ᵥ w) (Hᵀ *ᵥ z)=Hᵀ*Matrix.vecMulVec w z*H := by
  apply Matrix.ext; intro i j
  simp only [Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
theorem vec_sym (w : Axis → A) : (Matrix.vecMulVec w w)ᵀ=Matrix.vecMulVec w w := by
  apply Matrix.ext; intro i j; simp only [Matrix.transpose_apply,Matrix.vecMulVec_apply]; ring

theorem mp_add (φ : A →+* A) (M N : Spatial) : (M+N).map φ=M.map φ+N.map φ := by
  apply Matrix.ext; intro i j; exact map_add φ _ _
theorem mp_sub (φ : A →+* A) (M N : Spatial) : (M-N).map φ=M.map φ-N.map φ := by
  apply Matrix.ext; intro i j; exact map_sub φ _ _
theorem mp_neg (φ : A →+* A) (M : Spatial) : (-M).map φ= -M.map φ := by
  apply Matrix.ext; intro i j; exact map_neg φ _
theorem mp_mul (φ : A →+* A) (M N : Spatial) : (M*N).map φ=M.map φ*N.map φ := map_mul φ.mapMatrix M N
theorem mp_one (φ : A →+* A) : (1:Spatial).map φ=1 := map_one φ.mapMatrix
theorem mp_tr (φ : A →+* A) (M : Spatial) : (Mᵀ).map φ=(M.map φ)ᵀ := rfl
theorem cov_transpose (H X : Spatial) : (Hᵀ*X*H)ᵀ=Hᵀ*Xᵀ*H := by
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
theorem con_transpose (P X : Spatial) : (P*X*Pᵀ)ᵀ=P*Xᵀ*Pᵀ := by
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

section
variable {φ : A →+* A} {H P : Spatial} {σ σi : A} (fr : Frame φ H P σ σi)
variable {u : Slot → A} (so : Solution u)
local notation "T" => (transport φ H P σ σi u)
include fr
theorem c1 (W : Spatial) : H*(P*W)=W := by rw [← Matrix.mul_assoc,fr.right,Matrix.one_mul]
theorem c2 (W : Spatial) : Pᵀ*(Hᵀ*W)=W := by
  rw [← Matrix.mul_assoc,← Matrix.transpose_mul,fr.right,Matrix.transpose_one,Matrix.one_mul]
theorem c3 (W : Spatial) : P*(H*W)=W := by rw [← Matrix.mul_assoc,fr.left,Matrix.one_mul]
theorem c4 (W : Spatial) : Hᵀ*(Pᵀ*W)=W := by
  rw [← Matrix.mul_assoc,← Matrix.transpose_mul,fr.left,Matrix.transpose_one,Matrix.one_mul]
theorem c5 : H*P=1 := fr.right
theorem c6 : Pᵀ*Hᵀ=1 := by rw [← Matrix.transpose_mul,fr.right,Matrix.transpose_one]
theorem cvc (X Y Z : Spatial) : (Hᵀ*X*H)*(P*Y*Pᵀ)*(Hᵀ*Z*H)=Hᵀ*(X*Y*Z)*H := by
  simp only [Matrix.mul_assoc,c1 fr,c2 fr]
theorem vcv (X Y Z : Spatial) : (P*X*Pᵀ)*(Hᵀ*Y*H)*(P*Z*Pᵀ)=P*(X*Y*Z)*Pᵀ := by
  simp only [Matrix.mul_assoc,c1 fr,c2 fr]
theorem Dt_map (M : Spatial) : Dt (M.map φ)=(Dt M).map φ := by
  apply Matrix.ext; intro i j; exact fr.tφ _
theorem Dt_cov (M : Spatial) : Dt (Hᵀ*M.map φ*H)=Hᵀ*(Dt M).map φ*H := by
  rw [Dt_mul,Dt_mul,Dt_transpose,fr.tH,Dt_map fr]
  simp only [Matrix.transpose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
theorem Dt_con (M : Spatial) : Dt (P*M.map φ*Pᵀ)=P*(Dt M).map φ*Pᵀ := by
  rw [Dt_mul,Dt_mul,Dt_transpose,fr.tP,Dt_map fr]
  simp only [Matrix.transpose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
theorem tσi : d dt σi=0 := by
  have e := congrArg (d dt) fr.unit
  rw [d_mul,fr.tσ,zero_mul,zero_add,show (1:A)=scalar 1 from rfl,d_scalar] at e
  linear_combination σi*e-(d dt σi)*fr.unit
theorem unitR : σi*σ=1 := (mul_comm _ _).trans fr.unit
omit fr
theorem Gm_t : Gm T=Hᵀ*(Gm u).map φ*H := rfl
theorem Vm_t : Vm T=P*(Vm u).map φ*Pᵀ := rfl
theorem Km_t : Km T=Hᵀ*(Km u).map φ*H := rfl
theorem Fm_t : Fm T=Hᵀ*(Fm u).map φ*H := rfl
theorem ev_t : ev T=σ • (P *ᵥ fun c => φ (ev u c)) := rfl
theorem vol_t : T .volume=σ*φ (u .volume) := rfl
theorem ivol_t : T .invVolume=σi*φ (u .invVolume) := rfl
theorem jet_t (a i j : Axis) : T (.spatial a i j)=d (sp a) (T (.metric i j)) := rfl
include fr
theorem trK_t : trK T=φ (trK u) := by
  rw [trK_eq,trK_eq,Vm_t,Km_t,ctr_transform H P _ _ fr.right,map_ctr]
theorem f0_t : f0 T=Hᵀ *ᵥ fun c => φ (f0 u c) := by
  funext i
  have hv : Gm T *ᵥ ev T=σ • (Hᵀ *ᵥ ((Gm u).map φ *ᵥ fun c => φ (ev u c))) := by
    rw [Gm_t,ev_t,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_assoc,fr.right,Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  have hm (c : Axis) : φ ((Gm u *ᵥ ev u) c)=((Gm u).map φ *ᵥ fun c => φ (ev u c)) c := by
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]
  have hf (c : Axis) : φ (f0 u c)= -(φ (u .invVolume)*((Gm u).map φ *ᵥ fun c => φ (ev u c)) c) := by
    rw [f0_eq,map_neg,map_mul,hm]
  rw [f0_eq,hv,ivol_t]
  generalize ((Gm u).map φ *ᵥ fun c => φ (ev u c))=w at hf ⊢
  simp only [hf,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro c _
  linear_combination (-(φ (u .invVolume))*H c i*w c)*unitR fr
include so
omit fr in
theorem gs_t : (Gm T)ᵀ=Gm T := by rw [Gm_t,cov_transpose,← mp_tr,so.gs]
omit so in
theorem Mp_t : Mp T=Hᵀ*(Mp u).map φ*H := by
  have e : (Hᵀ*(Fm u).map φ*H)*(P*(Vm u).map φ*Pᵀ)*(Hᵀ*((Fm u).map φ)ᵀ*H)=
      Hᵀ*((Fm u).map φ*(Vm u).map φ*((Fm u).map φ)ᵀ)*H := cvc fr _ _ _
  rw [Mp_eq,Mp_eq,f0_t fr,cov_vec,Fm_t,Vm_t,cov_transpose,e]
  simp only [mp_add,mp_neg,mp_mul,mp_tr,map_vec,Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul]
omit so in
theorem mtr_t : mtr T=φ (mtr u) := by
  rw [mtr_eq,mtr_eq,Vm_t,Mp_t fr,f0_t fr,cov_vec,ctr_transform H P _ _ fr.right,
    ctr_transform H P _ _ fr.right,map_sub,map_ctr,map_ctr,map_vec]
theorem vg_t : Vm T*Gm T=1 := by
  rw [Vm_t,Gm_t]; simp only [Matrix.mul_assoc,c2 fr]
  rw [← Matrix.mul_assoc ((Vm u).map φ),← mp_mul,so.vg,mp_one,Matrix.one_mul,fr.left]
theorem Ricm_t : Ricm T=Hᵀ*(Ricm u).map φ*H := by
  have a : Ricm T=Matrix.of (spatialRic (spatialConn (Gm T) (Vm T))) := by
    apply Matrix.ext; intro i j; exact ricF_eq T (fun a i j => jet_t a i j) (gs_t so) i j
  have b : Ricm u=Matrix.of (spatialRic (spatialConn (Gm u) (Vm u))) := by
    apply Matrix.ext; intro i j; exact ricF_eq u so.jet so.gs i j
  rw [a,b]
  exact ricci_transition fr.toChange (Gm u) (Vm u) (Gm T) (Vm T) Gm_t so.gs (gs_t so) so.gv (vg_t fr so)
theorem Velm_t : Velm T=Hᵀ*(Velm u).map φ*H := by
  have s2 : φ two=two := fr.sc _
  have sl : φ lam=lam := fr.sc _
  have sh : φ hf=hf := fr.sc _
  rw [Velm_eq,Velm_eq,trK_t fr,mtr_t fr,Mp_t fr,Ricm_t fr so,Km_t,Vm_t,Gm_t,cvc fr]
  simp only [mp_add,mp_sub,mp_neg,map_smulM,mp_mul,map_mul,s2,sl,sh,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,Matrix.smul_mul]
omit fr
theorem dG : Dt (Gm u)=two • Km u := by
  apply Matrix.ext; intro i j; exact (so.eq (.metric i j)).trans (read_metric u i j)
theorem dV : Dt (Vm u)=mtwo • (Vm u*Km u*Vm u) := by
  apply Matrix.ext; intro i j
  exact ((so.eq (.inv i j)).trans (read_inv u i j)).trans (congrArg (mtwo*·) (inv_eq u i j))
theorem Ricm_sym : (Ricm u)ᵀ=Ricm u := by
  apply Matrix.ext; intro i j; change ricF u j i=ricF u i j
  rw [ricF_eq u so.jet so.gs,ricF_eq u so.jet so.gs]; exact so.rs j i
theorem Velm_sym : (Velm u)ᵀ=Velm u := by
  rw [Velm_eq]
  simp only [Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_neg,Matrix.transpose_smul,
    Matrix.transpose_mul,so.ks,so.vs,so.gs,Ricm_sym so,Mp_eq,vec_sym,Matrix.transpose_transpose,Matrix.mul_assoc]
theorem dK : Dt (Km u)=Velm u := by
  apply Matrix.ext; intro i j
  have e := (so.eq (.second i j)).trans (read_second u i j)
  have sy (a b : Axis) : vel u a b=vel u b a := congrFun (congrFun (Velm_sym so) b) a
  rcases le_total i j with h | h
  · rw [min_eq_left h,max_eq_right h] at e; exact e
  · rw [min_eq_right h,max_eq_left h] at e; exact e.trans (sy j i)
theorem dF (i j : Axis) : Dt (Fm u) i j=d (sp i) (f0 u j)-d (sp j) (f0 u i) :=
  (so.eq (.magnetic i j)).trans (read_magnetic u i j)
theorem dE (i : Axis) : d dt (u (.electric i))= -(∑ a, d (sp a) (Rs u a i)) :=
  ((so.eq (.electric i)).trans (read_electric u i)).trans (by rw [tri_sum]; rfl)
theorem dvol : d dt (u .volume)=trK u*u .volume := (so.eq .volume).trans (read_volume u)
theorem divol : d dt (u .invVolume)= -(trK u*u .invVolume) := (so.eq .invVolume).trans (read_invVolume u)
theorem Rs_sk : (Rs u)ᵀ= -Rs u := by
  rw [Rs_eq]
  simp only [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose,so.fs,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_assoc,smul_neg]
include fr
theorem t_metric (i j : Axis) : d dt (T (.metric i j))=two*T (.second i j) := by
  have e := congrFun (congrFun (Dt_cov fr (Gm u)) i) j
  have s2 : φ two=two := fr.sc _
  rw [dG so,map_smulM,s2,Matrix.mul_smul,Matrix.smul_mul] at e
  exact e
theorem t_inv (i j : Axis) : d dt (T (.inv i j))=mtwo*(Vm T*Km T*Vm T) i j := by
  have e := congrFun (congrFun (Dt_con fr (Vm u)) i) j
  have s2 : φ mtwo=mtwo := fr.sc _
  rw [dV so,map_smulM,s2,Matrix.mul_smul,Matrix.smul_mul,mp_mul,mp_mul] at e
  rw [Vm_t,Km_t,vcv fr]; exact e
theorem t_spatial (a i j : Axis) : d dt (T (.spatial a i j))=d (sp a) (two*T (.second i j)) := by
  rw [jet_t,commute dt (sp a),t_metric fr so]
theorem t_vol : d dt (T .volume)=trK T*T .volume := by
  rw [vol_t,d_mul,fr.tσ,fr.tφ,dvol so,trK_t fr,map_mul]; ring
theorem t_ivol : d dt (T .invVolume)= -(trK T*T .invVolume) := by
  rw [ivol_t,d_mul,tσi fr,fr.tφ,divol so,trK_t fr,map_neg,map_mul]; ring
theorem Velm_t_sym : (Velm T)ᵀ=Velm T := by rw [Velm_t fr so,cov_transpose,← mp_tr,Velm_sym so]
theorem t_second (a b : Axis) : d dt (T (.second a b))=vel T (min a b) (max a b) := by
  have e := congrFun (congrFun (Dt_cov fr (Km u)) a) b
  rw [dK so,← Velm_t fr so] at e
  have sy (a b : Axis) : vel T a b=vel T b a := congrFun (congrFun (Velm_t_sym fr so) b) a
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h]; exact e
  · rw [min_eq_right h,max_eq_left h]; exact e.trans (sy a b)
theorem t_magnetic (i j : Axis) : d dt (T (.magnetic i j))=d (sp i) (f0 T j)-d (sp j) (f0 T i) := by
  have e := congrFun (congrFun (Dt_cov fr (Fm u)) i) j
  refine e.trans ?_
  rw [f0_t fr]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,dF so,Matrix.mulVec,dotProduct,
    Fin.sum_univ_three,d_add,d_mul,fr.chain,map_sub,fr.mixed i j]
  ring
omit so in
theorem dP (a : Axis) : Dm a P= -(P*Dm a H*P) := by
  have e := congrArg (Dm a) fr.left
  rw [Dm_mul,Dm_one] at e
  have h := congrArg (fun N : Spatial => N*P) e
  simp only [Matrix.add_mul,Matrix.mul_assoc,fr.right,Matrix.mul_one,Matrix.zero_mul] at h
  rw [Matrix.mul_assoc]; exact eq_neg_of_add_eq_zero_left h
omit so in
/-- Divergence of a transported antisymmetric bivector density. -/
theorem divergence (N : Spatial) (hN : Nᵀ= -N) (i : Axis) :
    (∑ a, d (sp a) ((σ • (P*N.map φ*Pᵀ)) a i))=σ*∑ c, P i c*φ (∑ a, d (sp a) (N a c)) := by
  let B : Spatial := N.map φ*Pᵀ
  let S : Spatial := P*N.map φ*Pᵀ
  obtain ⟨Z,hZ⟩ : ∃ Z : Axis → Axis → A, ∀ a b, Z a b=σ*P a b := ⟨_,fun _ _ => rfl⟩
  have sk : Sᵀ= -S := by
    change (P*N.map φ*Pᵀ)ᵀ= -(P*N.map φ*Pᵀ)
    rw [con_transpose,← mp_tr,hN,mp_neg,Matrix.mul_neg,Matrix.neg_mul]
  have entry (a : Axis) : (σ • (P*N.map φ*Pᵀ)) a i=∑ b, Z a b*B b i := by
    have m : P*N.map φ*Pᵀ=P*B := Matrix.mul_assoc _ _ _
    rw [m]; change σ*(P*B) a i=_
    rw [Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hZ,mul_assoc]
  have first : (∑ a, ∑ b, d (sp a) (Z a b)*B b i)=0 := by
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro b _
    rw [← Finset.sum_mul]; simp only [hZ]; rw [fr.piola,zero_mul]
  have second : (∑ a, ∑ b, Z a b*d (sp a) (B b i))=σ*∑ a, (P*Dm a B) a i := by
    simp only [hZ,Matrix.mul_apply,Finset.mul_sum,mul_assoc,Dm,Matrix.of_apply]
  have dB (a : Axis) : Dm a B=weighted H a (fun x => (Dm x N).map φ)*Pᵀ-N.map φ*(Pᵀ*(Dm a H)ᵀ*Pᵀ) := by
    change Dm a (N.map φ*Pᵀ)=_
    rw [Dm_mul,Dm_pull fr.toChange,Dm_transpose,dP fr]
    simp only [Matrix.transpose_neg,Matrix.transpose_mul,Matrix.mul_neg,sub_eq_add_neg,Matrix.mul_assoc]
  have A1 : (∑ a, (P*(weighted H a (fun x => (Dm x N).map φ)*Pᵀ)) a i)=
      ∑ c, P i c*φ (∑ a, d (sp a) (N a c)) := by
    rw [contract fr.right]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,Dm,Matrix.of_apply,map_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  have A2 : (∑ a, (P*(N.map φ*(Pᵀ*(Dm a H)ᵀ*Pᵀ))) a i)=0 := by
    have r (a : Axis) : (P*(N.map φ*(Pᵀ*(Dm a H)ᵀ*Pᵀ))) a i=∑ c, (∑ f, S a f*d (sp a) (H c f))*P i c := by
      have m : P*(N.map φ*(Pᵀ*(Dm a H)ᵀ*Pᵀ))=S*(Dm a H)ᵀ*Pᵀ := by simp only [S,Matrix.mul_assoc]
      rw [m,Matrix.mul_apply]; apply Finset.sum_congr rfl; intro c _
      rw [Matrix.mul_apply]; rfl
    simp only [r]; rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro c _
    rw [← Finset.sum_mul,skew_sym S sk (fun a f => d (sp a) (H c f)) (fun a f => fr.mixed a f c),zero_mul]
  calc (∑ a, d (sp a) ((σ • (P*N.map φ*Pᵀ)) a i))
      =∑ a, ∑ b, (d (sp a) (Z a b)*B b i+Z a b*d (sp a) (B b i)) := by
        apply Finset.sum_congr rfl; intro a _
        rw [entry,d_sum]; exact Finset.sum_congr rfl fun b _ => d_mul _ _ _
    _=(∑ a, ∑ b, d (sp a) (Z a b)*B b i)+∑ a, ∑ b, Z a b*d (sp a) (B b i) := by
        simp only [Finset.sum_add_distrib]
    _=σ*∑ a, (P*Dm a B) a i := by rw [first,zero_add,second]
    _=_ := by
        congr 1
        simp only [dB,Matrix.mul_sub,Matrix.sub_apply,Finset.sum_sub_distrib,A1,A2,sub_zero]
omit so in
theorem Rs_t : Rs T=σ • (P*(Rs u).map φ*Pᵀ) := by
  have e : (P*(Vm u).map φ*Pᵀ)*(Hᵀ*(Fm u).map φ*H)*(P*((Vm u).map φ)ᵀ*Pᵀ)=
      P*((Vm u).map φ*(Fm u).map φ*((Vm u).map φ)ᵀ)*Pᵀ := vcv fr _ _ _
  rw [Rs_eq,Rs_eq,vol_t,Vm_t,Fm_t,con_transpose,map_smulM,mp_mul,mp_mul,mp_tr,e,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul]
theorem t_electric (i : Axis) : d dt (T (.electric i))= -(∑ a, d (sp a) (Rs T a i)) := by
  have tp (c : Axis) : d dt (P i c)=0 := congrFun (congrFun fr.tP i) c
  rw [Rs_t fr,divergence fr _ (Rs_sk so)]
  change d dt (σ*(P *ᵥ fun c => φ (u (.electric c))) i)=_
  simp only [Matrix.mulVec,dotProduct,d_mul,d_sum,fr.tσ,fr.tφ,dE so,tp,zero_mul,zero_add,map_neg,
    mul_neg,Finset.sum_neg_distrib]
/-- The transported fields solve the same reduced Gaussian-time system. -/
theorem transport_evolution (s : Slot) :
    d dt (T s)=germEval T (EinsteinEvolution.rhs (-3) s) := by
  cases s with
  | metric i j => rw [read_metric]; exact t_metric fr so i j
  | inv i j => rw [read_inv,inv_eq]; exact t_inv fr so i j
  | second a b => rw [read_second]; exact t_second fr so a b
  | spatial a i j => rw [read_spatial]; exact t_spatial fr so a i j
  | magnetic i j => rw [read_magnetic]; exact t_magnetic fr so i j
  | electric i => rw [read_electric,tri_sum]; exact t_electric fr so i
  | volume => rw [read_volume]; exact t_vol fr so
  | invVolume => rw [read_invVolume]; exact t_ivol fr so
end
end Treelabs.TimeEquations
