import SpatialNaturality
import SpatialEinstein
noncomputable section
namespace Treelabs.TimeForms
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.EvolutionProgram
open Treelabs.SeedGeometry Treelabs.GaussianRicci Treelabs.MaxwellEvolution Treelabs.SpatialNaturality
open scoped Matrix BigOperators
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

/-! Closed forms of the right-hand sides of the reduced Gaussian-time system
for an arbitrary collection of analytic germs. -/
variable (u : Slot → A)
def two : A := scalar ((2:ℝ):ℂ)
def mtwo : A := scalar ((-2:ℝ):ℂ)
def hf : A := scalar ((1/2:ℝ):ℂ)
def lam : A := scalar ((-3:ℝ):ℂ)
def trK : A := tri fun i => tri fun j => u (.inv i j)*u (.second i j)
def f0 (i : Axis) : A := -(u .invVolume*tri fun a => u (.metric i a)*u (.electric a))
def raised (i j : Axis) : A :=
  u .volume*tri fun a => tri fun b => u (.inv i a)*u (.inv j b)*u (.magnetic a b)
def gam (a i j : Axis) : A :=
  hf*tri fun b => u (.inv a b)*(u (.spatial i b j)+u (.spatial j b i)-u (.spatial b i j))
def ricF (i j : Axis) : A := tri fun a =>
  (d (sp a) (gam u a i j)-d (sp j) (gam u a i a))+
    tri fun b => gam u a a b*gam u b i j-gam u a j b*gam u b i a
def mp (i j : Axis) : A := -(f0 u i*f0 u j)+
  tri fun a => tri fun b => u (.inv a b)*u (.magnetic i a)*u (.magnetic j b)
def trv (M : Axis → Axis → A) : A := tri fun i => tri fun j => u (.inv i j)*M i j
def mtr : A := trv u (mp u)-trv u (fun a b => f0 u a*f0 u b)
def stressF (i j : Axis) : A := two*mp u i j-hf*u (.metric i j)*mtr u
def quad (i j : Axis) : A := tri fun c => tri fun e => u (.second i c)*u (.inv c e)*u (.second e j)
def vel (i j : Axis) : A :=
  (-(trK u*u (.second i j))+two*quad u i j+lam*u (.metric i j)+stressF u i j)-ricF u i j

theorem read_metric (i j : Axis) :
    germEval u (EinsteinEvolution.rhs (-3) (.metric i j))=two*u (.second i j) := rfl
theorem read_inv (i j : Axis) :
    germEval u (EinsteinEvolution.rhs (-3) (.inv i j))=
      mtwo*tri fun a => tri fun b => u (.inv i a)*u (.second a b)*u (.inv b j) := rfl
theorem read_spatial (a i j : Axis) :
    germEval u (EinsteinEvolution.rhs (-3) (.spatial a i j))=d (sp a) (two*u (.second i j)) := rfl
theorem read_volume : germEval u (EinsteinEvolution.rhs (-3) .volume)=trK u*u .volume := rfl
theorem read_invVolume : germEval u (EinsteinEvolution.rhs (-3) .invVolume)= -(trK u*u .invVolume) := rfl
theorem read_electric (i : Axis) :
    germEval u (EinsteinEvolution.rhs (-3) (.electric i))= -(tri fun a => d (sp a) (raised u a i)) := rfl
theorem read_magnetic (i j : Axis) :
    germEval u (EinsteinEvolution.rhs (-3) (.magnetic i j))=d (sp i) (f0 u j)-d (sp j) (f0 u i) := by
  simp only [sub_eq_add_neg]; rfl
theorem read_second (a b : Axis) :
    germEval u (EinsteinEvolution.rhs (-3) (.second a b))=vel u (min a b) (max a b) := by
  simp only [vel,ricF,gam,stressF,mtr,trv,mp,quad,tri,sub_eq_add_neg]; rfl
end Treelabs.TimeForms
