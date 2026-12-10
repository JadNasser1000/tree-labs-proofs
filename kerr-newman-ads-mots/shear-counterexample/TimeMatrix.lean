import TimeForms
noncomputable section
namespace Treelabs.TimeMatrix
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.GaussianRicci Treelabs.MaxwellEvolution Treelabs.SpatialNaturality
open Treelabs.TimeForms
open scoped Matrix BigOperators
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

/-! Matrix forms of the reduced right-hand sides. -/
variable (u : Slot → A)
def Gm : Spatial := Matrix.of fun i j => u (.metric i j)
def Vm : Spatial := Matrix.of fun i j => u (.inv i j)
def Km : Spatial := Matrix.of fun i j => u (.second i j)
def Fm : Spatial := Matrix.of fun i j => u (.magnetic i j)
def ev (i : Axis) : A := u (.electric i)
def ctr (M N : Spatial) : A := ∑ i, ∑ j, M i j*N i j
def Mp : Spatial := Matrix.of (mp u)
def Rs : Spatial := Matrix.of (raised u)
def Velm : Spatial := Matrix.of (vel u)
def Ricm : Spatial := Matrix.of (ricF u)
theorem tri_sum (f : Axis → A) : tri f=∑ a, f a := (Fin.sum_univ_three f).symm
theorem ctr_trace (M N : Spatial) : ctr M N=(M*N.transpose).trace := by
  simp only [ctr,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
theorem ctr_transform (H P V K : Spatial) (hp : H*P=1) :
    ctr (P*V*P.transpose) (H.transpose*K*H)=ctr V K := by
  have ph (X : Spatial) : P.transpose*(H.transpose*X)=X := by
    rw [← Matrix.mul_assoc,← Matrix.transpose_mul,hp,Matrix.transpose_one,Matrix.one_mul]
  rw [ctr_trace,ctr_trace]
  calc (P*V*P.transpose*(H.transpose*K*H).transpose).trace=(P*(V*K.transpose*H)).trace := by
        congr 1
        simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,ph]
       _=((V*K.transpose*H)*P).trace := Matrix.trace_mul_comm _ _
       _=(V*K.transpose).trace := by rw [Matrix.mul_assoc,hp,Matrix.mul_one]
theorem trK_eq : trK u=ctr (Vm u) (Km u) := by simp only [trK,ctr,tri_sum]; rfl
theorem trv_eq (M : Axis → Axis → A) : trv u M=ctr (Vm u) (Matrix.of M) := by
  simp only [trv,ctr,tri_sum]; rfl
theorem f0_eq (i : Axis) : f0 u i= -(u .invVolume*(Gm u *ᵥ ev u) i) := by
  simp only [f0,tri_sum]; rfl
theorem quad_eq : (Matrix.of (quad u) : Spatial)=Km u*Vm u*Km u := by
  apply Matrix.ext; intro i j
  simp only [quad,tri_sum,Matrix.mul_apply,Matrix.of_apply,Km,Vm,Finset.sum_mul]
  exact Finset.sum_comm
theorem inv_eq (i j : Axis) :
    (tri fun a => tri fun b => u (.inv i a)*u (.second a b)*u (.inv b j))=(Vm u*Km u*Vm u) i j := by
  simp only [tri_sum,Matrix.mul_apply,Matrix.of_apply,Km,Vm,Finset.sum_mul]
  exact Finset.sum_comm
theorem Mp_eq : Mp u= -Matrix.vecMulVec (f0 u) (f0 u)+Fm u*Vm u*(Fm u).transpose := by
  apply Matrix.ext; intro i j
  simp only [Mp,mp,tri_sum,Matrix.add_apply,Matrix.neg_apply,Matrix.vecMulVec_apply,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.of_apply,Fm,Vm,Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
theorem Rs_eq : Rs u=u .volume • (Vm u*Fm u*(Vm u).transpose) := by
  apply Matrix.ext; intro i j
  simp only [Rs,raised,tri_sum,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.of_apply,Fm,Vm,Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
theorem mtr_eq : mtr u=ctr (Vm u) (Mp u)-ctr (Vm u) (Matrix.vecMulVec (f0 u) (f0 u)) := by
  simp only [mtr,trv_eq]; rfl
theorem half_hf : hf=Curvature.half := by simp [hf,Curvature.half]
theorem gam_eq (hp : ∀ a i j, u (.spatial a i j)=d (sp a) (u (.metric i j))) (k i j : Axis) :
    gam u k i j=spatialConn (Gm u) (Vm u) i k j := by
  simp only [gam,tri_sum,hp,spatialConn,spatialLower,Matrix.of_apply,Gm,Vm,Finset.mul_sum,half_hf]
  exact Finset.sum_congr rfl fun b _ => by ring
theorem ricF_eq (hp : ∀ a i j, u (.spatial a i j)=d (sp a) (u (.metric i j)))
    (gs : (Gm u).transpose=Gm u) (i j : Axis) :
    ricF u i j=spatialRic (spatialConn (Gm u) (Vm u)) i j := by
  have tor := torsion (Gm u) (Vm u) gs
  simp only [ricF,tri_sum,gam_eq u hp,spatialRic]
  apply Finset.sum_congr rfl; intro a _
  rw [tor i j a,tor i a a,Finset.sum_sub_distrib]
  simp only [tor i j,tor i a]; abel
theorem vel_entry (i j : Axis) :
    vel u i j= -(trK u*Km u i j)+two*(Km u*Vm u*Km u) i j+lam*Gm u i j+
      (two*Mp u i j-hf*Gm u i j*mtr u)-Ricm u i j := by
  rw [← quad_eq]; rfl
theorem Velm_eq : Velm u= -(trK u • Km u)+two • (Km u*Vm u*Km u)+lam • Gm u+
    (two • Mp u-(hf*mtr u) • Gm u)-Ricm u := by
  apply Matrix.ext; intro i j
  simp only [Velm,Matrix.of_apply,vel_entry,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul]; ring
end Treelabs.TimeMatrix
