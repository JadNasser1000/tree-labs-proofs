import SphereForms

/-! # Treelabs #13: equality with nonvanishing outgoing shear

The two-chart Einstein–Maxwell spacetime (Λ = −3) of `Atlas.two_chart_spacetime`,
built on the non-rotating time-symmetric seed, contains the two-sphere
`Σ = {t = 0, s = 0}`.  This module proves, from the Levi-Civita connection and
Ricci tensor of the chart metric, that `Σ` is a round marginally outer trapped
sphere with vanishing normal connection and constant normal electric field,
that its past-null stability operator is `L₀ = −Δ_Σ`, that equality holds in the
area–charge and area–angular-momentum–charge inequalities, and that its
outgoing null shear is not zero. -/
noncomputable section
namespace Treelabs.ShearCounterexample
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.SeedSignature Treelabs.SeedGeometry Treelabs.Curvature
open Treelabs.SeedCharts Treelabs.SeedTime Treelabs.RealTime Treelabs.EvolutionProgram
open Treelabs.TimeEvolution Treelabs.PlaneField Treelabs.Atlas Treelabs.SphereData Treelabs.SphereForms
open Treelabs.RealCurvature Treelabs.PlaneArea Treelabs.Nagumo Filter
open scoped Topology
set_option maxHeartbeats 2000000

/-! ### The explicit shear tensor -/
private def bD (z : Point) : Point →L[ℂ] ℂ :=
  (2*z 0) • ContinuousLinearMap.proj 0 + (2*z 1) • ContinuousLinearMap.proj 1
private theorem b_deriv (z : Point) : HasFDerivAt b (bD z) z := by
  have c (a : I) : HasFDerivAt (fun w : Point => w a) (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ) z :=
    (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).hasFDerivAt
  have h1 := (((c 0).pow 2).add ((c 1).pow 2)).const_add 1
  refine h1.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [bD]
private theorem bD_axis (z : Point) (i : I) : bD z (axis i) = 2*z i := by
  fin_cases i <;> simp [bD,axis]

/-- Differential of the latitude function `x = (1 − |z|²)/(1 + |z|²)`. -/
theorem D_latitude (z : Point) (hb : b z ≠ 0) (k : I) :
    D k (latitude true) z = -4*z k/(b z)^2 := by
  have hf : HasFDerivAt (fun w => 2-b w) (-(bD z)) z := (b_deriv z).const_sub 2
  have hi := (hasDerivAt_inv hb).comp_hasFDerivAt z (b_deriv z)
  have h1 := hf.mul hi
  have e : latitude true = fun w => (2-b w)*(b w)⁻¹ := by
    funext w; unfold latitude b; simp only [↓reduceIte,one_mul,div_eq_mul_inv]; congr 1; ring
  have h2 : HasFDerivAt (fun w => (2-b w)*(b w)⁻¹)
      ((2-b z) • -(b z^2)⁻¹ • bD z+(b z)⁻¹ • -bD z) z := h1
  unfold D; rw [e,h2.fderiv]
  simp [bD_axis]
  field_simp; ring

/-- The prescribed shear tensor in a stereographic chart:
`8 (2 z_a z_c − |z|² δ_ac)/(1 + |z|²)⁴`, i.e. `½ sin²θ (dθ² − sin²θ dφ²)`. -/
theorem shear_formula (z : Point) (hb : b z ≠ 0) (a c : I) :
    shear true z a c = 8*(2*z a*z c-t z*ident a c)/(b z)^4 := by
  unfold shear
  simp only [D_latitude z hb,tr2,inv_val z hb,h_val]
  fin_cases a <;> fin_cases c <;> simp [ident,t] <;> field_simp <;> ring

/-! ### Intrinsic and extrinsic geometry of the sphere -/
theorem induced_round (n : Bool) (y : I → ℝ) : induced n y = h (embed y) :=
  funext fun a => funext fun c => g_ac n y a c

/-- The outgoing null second fundamental form at the sphere point with coordinate `y`. -/
theorem outgoing_explicit (n : Bool) (y : I → ℝ) (a c : I) :
    nullForm n kup (cen y) a c =
      8*(2*embed y a*embed y c-t (embed y)*ident a c)/(b (embed y))^4 := by
  rw [outgoing_form,shear_formula _ (center_data y)]

/-- Null expansion `θ = q^{ac} χ_{ac}` of the sphere along the normal `v`. -/
def expansion (n : Bool) (v : Index → ℂ) (y : I → ℝ) : ℂ :=
  tr2 fun a => tr2 fun c => inverse (induced n y) a c*nullForm n v (cen y) a c
/-- Squared norm `|χ|² = q^{ac} q^{ed} χ_{ae} χ_{cd}` of a null second fundamental form. -/
def formNorm (n : Bool) (v : Index → ℂ) (y : I → ℝ) : ℂ :=
  tr2 fun a => tr2 fun c => tr2 fun e => tr2 fun d =>
    inverse (induced n y) a c*inverse (induced n y) e d*nullForm n v (cen y) a e*nullForm n v (cen y) c d

/-- Both null expansions vanish: the sphere is marginally trapped. -/
theorem marginal (n : Bool) (y : I → ℝ) : expansion n kup y = 0 ∧ expansion n lup y = 0 := by
  have hb := center_data y
  constructor
  · simp only [expansion,tr2,induced_round,inv_val _ hb,outgoing_explicit]
    simp [ident,t]; field_simp; ring
  · simp only [expansion,tr2,induced_round,inv_val _ hb,ingoing_form,shear_formula _ hb]
    simp [ident,t]; field_simp; ring

/-- `|χ^{(k)}|² = 8|y|⁴/(1+|y|²)⁴ = ½ sin⁴θ`. -/
theorem shear_norm (n : Bool) (y : I → ℝ) :
    formNorm n kup y = 8*(t (embed y))^2/(b (embed y))^4 := by
  have hb := center_data y
  simp only [formNorm,tr2,induced_round,inv_val _ hb,outgoing_explicit]
  simp [ident,t]; field_simp; ring

/-! ### The past-null stability operator -/
/-- Laplace–Beltrami operator of a metric `q` on a chart of the sphere. -/
def laplace (q : (I → ℝ) → Tensor) (ψ : (I → ℝ) → ℂ) (y : I → ℝ) : ℂ :=
  tr2 fun a => tr2 fun c => inverse (q y) a c*
    (Dr a (fun x => Dr c ψ x) y-tr2 fun d => realGa q y d a c*Dr d ψ y)
/-- Divergence of a one-form with respect to `q`. -/
def divergence (q : (I → ℝ) → Tensor) (ω : (I → ℝ) → I → ℂ) (y : I → ℝ) : ℂ :=
  tr2 fun a => tr2 fun c => inverse (q y) a c*
    (Dr a (fun x => ω x c) y-tr2 fun d => realGa q y d a c*ω y d)
/-- The past-null stability operator of the sphere,
`L₀ψ = −Δψ + 2 ω^a D_a ψ + (½ R_Σ − |ω|² + D_a ω^a − G(k,ℓ)) ψ`,
with every coefficient computed from the chart metric of the spacetime. -/
def L0 (n : Bool) (ψ : (I → ℝ) → ℂ) (y : I → ℝ) : ℂ :=
  -laplace (induced n) ψ y+
  2*(tr2 fun a => tr2 fun c => inverse (induced n y) a c*connection n (cen y) a*Dr c ψ y)+
  (realScalar (induced n) y/2-
    (tr2 fun a => tr2 fun c => inverse (induced n y) a c*connection n (cen y) a*connection n (cen y) c)+
    divergence (induced n) (fun x a => connection n (cen x) a) y-
    einsteinOn n (cen y) kup lup)*ψ y

/-- The scalar curvature of the induced metric, computed with real coordinate derivatives. -/
theorem sphere_scalar (n : Bool) (y : I → ℝ) : realScalar (induced n) y = 2 :=
  (realScalar_congr _ _ (fun x => induced_round n x) y).trans (round_realScalar y)

/-- `L₀ = −Δ_Σ`. -/
theorem L0_laplace (n : Bool) (y : I → ℝ) (hv : Electrovac n (cen y)) (ψ : (I → ℝ) → ℂ) :
    L0 n ψ y = -laplace (induced n) ψ y := by
  have hD (a : I) : Dr a (fun _ : I → ℝ => (0:ℂ)) y = 0 := by simp [Dr]
  unfold L0 divergence
  simp only [connection_zero,sphere_scalar,einstein_kl n y hv,hD]
  simp [tr2]

/-- The constant function 1 is a positive solution of `L₀ψ = 0`: the sphere is
past-null stably outermost, with principal eigenvalue zero. -/
theorem L0_one (n : Bool) (y : I → ℝ) (hv : Electrovac n (cen y)) : L0 n (fun _ => 1) y = 0 := by
  have hD (a : I) : Dr a (fun _ : I → ℝ => (1:ℂ)) = fun _ => 0 := by funext x; simp [Dr]
  have hD0 (a : I) : Dr a (fun _ : I → ℝ => (0:ℂ)) y = 0 := by simp [Dr]
  rw [L0_laplace n y hv]
  simp [laplace,hD,hD0,tr2]

/-! ### Axisymmetry of the horizon data -/
/-- Rotation of a stereographic chart about its pole by the angle with cosine `c` and sine `s`. -/
def rot (c s : ℝ) (y : I → ℝ) : I → ℝ := fun i => if i=0 then c*y 0-s*y 1 else s*y 0+c*y 1
/-- The Jacobian of `rot c s`. -/
def rotM (c s : ℝ) (i a : I) : ℂ :=
  if i=0 then (if a=0 then (c:ℂ) else -(s:ℂ)) else (if a=0 then (s:ℂ) else (c:ℂ))
/-- Pull-back of a covariant two-tensor by `rot c s`. -/
def pullRot (c s : ℝ) (T : Tensor) : Tensor :=
  fun a e => tr2 fun i => tr2 fun j => rotM c s i a*rotM c s j e*T i j

/-- The induced metric and both null second fundamental forms of the sphere
are invariant under the rotations about the axis through the poles. -/
theorem axisymmetric (n : Bool) (c s : ℝ) (hc : c^2+s^2=1) (y : I → ℝ) :
    pullRot c s (induced n (rot c s y)) = induced n y ∧
    pullRot c s (nullForm n kup (cen (rot c s y))) = nullForm n kup (cen y) ∧
    pullRot c s (nullForm n lup (cen (rot c s y))) = nullForm n lup (cen y) := by
  have hC : (c:ℂ)^2+(s:ℂ)^2 = 1 := by exact_mod_cast hc
  let z := embed (rot c s y)
  have z0 : z 0 = c*embed y 0-s*embed y 1 := by simp [z,embed,rot]
  have z1 : z 1 = s*embed y 0+c*embed y 1 := by simp [z,embed,rot]
  have ht : t z = t (embed y) := by
    simp only [t,z0,z1]; linear_combination (embed y 0^2+embed y 1^2)*hC
  have hbz : b z = b (embed y) := by simp only [b,ht]
  have O (a e : I) : rotM c s 0 a*rotM c s 0 e+rotM c s 1 a*rotM c s 1 e = ident a e := by
    fin_cases a <;> fin_cases e <;> simp [rotM,ident]
    · linear_combination hC
    · ring
    · ring
    · linear_combination hC
  have V (a : I) : rotM c s 0 a*z 0+rotM c s 1 a*z 1 = embed y a := by
    rw [z0,z1]
    fin_cases a <;> simp [rotM]
    · linear_combination (embed y 0)*hC
    · linear_combination (embed y 1)*hC
  have i00 : ident 0 0 = 1 := by simp [ident]
  have i11 : ident 1 1 = 1 := by simp [ident]
  have i01 : ident 0 1 = 0 := by simp [ident]
  have i10 : ident 1 0 = 0 := by simp [ident]
  have metricPart : pullRot c s (induced n (rot c s y)) = induced n y := by
    funext a e
    simp only [pullRot,tr2,induced_round,h_val]
    change _*_*(4/(b z)^2*_)+_*_*(4/(b z)^2*_)+(_*_*(4/(b z)^2*_)+_*_*(4/(b z)^2*_)) = _
    rw [hbz,i00,i11,i01,i10]
    linear_combination (4/(b (embed y))^2)*O a e
  have shearPart : pullRot c s (nullForm n kup (cen (rot c s y))) = nullForm n kup (cen y) := by
    funext a e
    have VV : (rotM c s 0 a*z 0+rotM c s 1 a*z 1)*(rotM c s 0 e*z 0+rotM c s 1 e*z 1) =
        embed y a*embed y e := by rw [V a,V e]
    simp only [pullRot,tr2,outgoing_explicit]
    change _*_*(8*(2*z 0*z 0-t z*_)/(b z)^4)+_*_*(8*(2*z 0*z 1-t z*_)/(b z)^4)+
      (_*_*(8*(2*z 1*z 0-t z*_)/(b z)^4)+_*_*(8*(2*z 1*z 1-t z*_)/(b z)^4)) = _
    rw [hbz,ht,i00,i11,i01,i10]
    linear_combination (16/(b (embed y))^4)*VV-(8*t (embed y)/(b (embed y))^4)*O a e
  refine ⟨metricPart,shearPart,?_⟩
  funext a e
  have hs := congrFun (congrFun shearPart a) e
  simp only [pullRot,tr2,ingoing_form,← outgoing_form n] at hs ⊢
  linear_combination (-1:ℂ)*hs

/-! ### Area, charge and angular momentum -/
/-- The area density `√det q` of the sphere in the chart `n`. -/
def areaDensity (n : Bool) (y : I → ℝ) : ℝ := Real.sqrt (det (induced n y)).re
theorem b_real (y : I → ℝ) : b (embed y) = ((1+(y 0^2+y 1^2) : ℝ) : ℂ) := by
  simp [b,t,embed]
theorem areaDensity_val (n : Bool) (y : I → ℝ) : areaDensity n y = 4/(1+(y 0^2+y 1^2))^2 := by
  have hd : det (induced n y) = (((4/(1+(y 0^2+y 1^2))^2)^2 : ℝ) : ℂ) := by
    rw [induced_round,regular_seed_determinant,b_real]; push_cast; ring
  unfold areaDensity
  rw [hd,Complex.ofReal_re,Real.sqrt_sq (by positivity)]

/-- The area of the sphere: the two closed unit discs of the north and south
stereographic charts are the two closed hemispheres. -/
def area : ℝ := (∫ y in unitDisc, areaDensity true y)+∫ y in unitDisc, areaDensity false y
/-- The electric charge `Q = (1/4π) ∫ E⊥ dA`. -/
def charge : ℝ := 1/(4*Real.pi)*
  ((∫ y in unitDisc, (fieldOn true (cen y) kup lup).re*areaDensity true y)+
   ∫ y in unitDisc, (fieldOn false (cen y) kup lup).re*areaDensity false y)
/-- The Komar angular momentum `J = (1/8π) ∫ ω(η) dA` about the axis through the
poles, `η = y⁰ ∂₁ − y¹ ∂₀` being the rotation field. -/
def komar : ℝ := 1/(8*Real.pi)*
  ((∫ y in unitDisc, (connection true (cen y) 0*(-(y 1:ℂ))+connection true (cen y) 1*(y 0:ℂ)).re*
      areaDensity true y)+
   ∫ y in unitDisc, (connection false (cen y) 0*(-(y 1:ℂ))+connection false (cen y) 1*(y 0:ℂ)).re*
      areaDensity false y)

theorem area_val : area = 4*Real.pi := by
  unfold area; simp only [areaDensity_val]; rw [hemisphere_area]; ring
theorem charge_val : charge = 2 := by
  have hp := Real.pi_ne_zero
  have h2 : ((2:ℂ)).re = 2 := by norm_num
  unfold charge; simp only [areaDensity_val,electric_normal,h2]
  rw [hemisphere_flux]; field_simp; ring
theorem komar_val : komar = 0 := by
  unfold komar; simp [connection_zero]

/-! ### The final statement -/
/-- The horizon data at the point of the sphere `Σ = {t = 0, s = 0}` with
stereographic coordinate `y` in the chart `n`. -/
structure HorizonPoint (n : Bool) (y : I → ℝ) : Prop where
  /-- `k`, `ℓ` are null, `g(k,ℓ) = −1`, and both are normal to `Σ`. -/
  normals : inner n (cen y) kup kup = 0 ∧ inner n (cen y) lup lup = 0 ∧
    inner n (cen y) kup lup = -1 ∧
    (∀ a, lower n (cen y) kup (tg a) = 0) ∧ (∀ a, lower n (cen y) lup (tg a) = 0)
  /-- The induced metric is the unit round metric. -/
  round : ∀ a c, induced n y a c = 4/(b (embed y))^2*ident a c
  /-- Its scalar curvature is 2. -/
  curvature : realScalar (induced n) y = 2
  /-- The outgoing null second fundamental form. -/
  outgoing : ∀ a c, nullForm n kup (cen y) a c =
    8*(2*embed y a*embed y c-t (embed y)*ident a c)/(b (embed y))^4
  /-- Time symmetry. -/
  ingoing : ∀ a c, nullForm n lup (cen y) a c = -nullForm n kup (cen y) a c
  /-- `θ^{(k)} = θ^{(ℓ)} = 0`. -/
  marginal : expansion n kup y = 0 ∧ expansion n lup y = 0
  /-- `|χ^{(k)}|² = ½ sin⁴θ`. -/
  shear : formNorm n kup y = 8*(t (embed y))^2/(b (embed y))^4
  /-- The normal connection vanishes. -/
  torsion : ∀ a, connection n (cen y) a = 0
  /-- `E⊥ = 2`. -/
  electric : fieldOn n (cen y) kup lup = 2
  /-- `B⊥ = 0`: the Maxwell form has no component tangent to `Σ`. -/
  magnetic : ∀ a c, FF n (tg a) (tg c) (cen y) = 0
  /-- `G(k,ℓ) = Λ + E⊥² = 1`. -/
  einstein : einsteinOn n (cen y) kup lup = 1
  /-- `L₀ = −Δ_Σ`. -/
  operator : ∀ ψ : (I → ℝ) → ℂ, L0 n ψ y = -laplace (induced n) ψ y
  /-- The positive function `ψ ≡ 1` satisfies `L₀ψ = 0`. -/
  stable : L0 n (fun _ => 1) y = 0

theorem horizon_point (n : Bool) (y : I → ℝ) (hv : Electrovac n (cen y)) : HorizonPoint n y where
  normals := null_normals n y
  round := fun a c => by rw [induced_round,h_val]
  curvature := sphere_scalar n y
  outgoing := outgoing_explicit n y
  ingoing := fun a c => by rw [ingoing_form,outgoing_form]
  marginal := marginal n y
  shear := shear_norm n y
  torsion := connection_zero n y
  electric := electric_normal n y
  magnetic := F_ac n y
  einstein := einstein_kl n y hv
  operator := L0_laplace n y hv
  stable := L0_one n y hv

/-- The equatorial point `y = (1,0)` of the north chart. -/
def equatorPoint : I → ℝ := fun i => if i=0 then 1 else 0
theorem equator_shear (n : Bool) : nullForm n kup (cen equatorPoint) 0 0 = 1/2 := by
  rw [outgoing_explicit]
  simp [embed,equatorPoint,t,b,ident]; norm_num

/-- **Treelabs #13.** There is a real-analytic Einstein–Maxwell spacetime with
cosmological constant `Λ = −3` (two stereographic charts glued by inversion,
Gaussian time `|t| < ε`, collar `|s| < ε`) in which the sphere `Σ = {t = 0, s = 0}`
is an axisymmetric marginally outer trapped surface that is past-null stably
outermost (`L₀ = −Δ_Σ`, with the positive solution `ψ ≡ 1`), has area `4π`,
charge `2` and zero angular momentum, saturates both the charge bound
`4πQ² ≤ A(1 − ΛA/4π)` and the area–angular-momentum–charge inequality, and
nevertheless has nonvanishing outgoing null shear. -/
theorem shear_counterexample : ∃ ε > 0,
    (∀ n p, InChart ε p → Electrovac n p) ∧
    (∀ n p, InChart ε p → 1/9<p.2 1^2+p.2 2^2 → InChart ε (invR p) ∧ Glued n p) ∧
    (∀ n y, y 0^2+y 1^2<9 → InChart ε (cen y) ∧ HorizonPoint n y) ∧
    (∀ n (c s : ℝ) y, c^2+s^2=1 →
      pullRot c s (induced n (rot c s y)) = induced n y ∧
      pullRot c s (nullForm n kup (cen (rot c s y))) = nullForm n kup (cen y) ∧
      pullRot c s (nullForm n lup (cen (rot c s y))) = nullForm n lup (cen y)) ∧
    area = 4*Real.pi ∧ charge = 2 ∧ komar = 0 ∧
    4*Real.pi*charge^2 = area*(1-(-3)*area/(4*Real.pi)) ∧
    (8*Real.pi*komar)^2+(4*Real.pi*charge^2)^2 =
      area^2*(1-(-3)*area/(4*Real.pi))*(1-(-3)*area/(12*Real.pi))-2/3*(-3)*area^2*charge^2 ∧
    nullForm true kup (cen equatorPoint) 0 0 = 1/2 ∧
    formNorm true kup equatorPoint ≠ 0 := by
  obtain ⟨ε,hε,hE,hG⟩ := two_chart_spacetime
  have hp := Real.pi_ne_zero
  refine ⟨ε,hε,hE,hG,fun n y hy => ?_,fun n c s y hc => axisymmetric n c s hc y,
    area_val,charge_val,komar_val,?_,?_,equator_shear true,?_⟩
  · have hb := cen_box ε hε y hy
    exact ⟨hb,horizon_point n y (hE n _ hb)⟩
  · rw [area_val,charge_val]; field_simp; ring
  · rw [area_val,charge_val,komar_val]; field_simp; ring
  · rw [shear_norm]
    simp [embed,equatorPoint,t,b]
end Treelabs.ShearCounterexample
