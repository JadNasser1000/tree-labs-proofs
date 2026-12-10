module
public import KerrNewmanAdSMOTS.AreaCoordinates
public import KerrNewmanAdSMOTS.NullVariation
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.HorizonFrame
open NullVariation

/-- Maxwell two-form in a normalized null frame (k,l,e₁,e₂).
The four transverse components are arbitrary. -/
def field (e b u v w z : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,e,u,v],![-e,0,w,z],![-u,-w,0,b],![-v,-z,-b,0]]

/-- Raise a covector index with g(k,l)=-1 and a positive orthonormal
tangential block. This calculates 8π T_EM(k,l) from the stress tensor. -/
def stressKL (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  let swap : Fin 4 → Fin 4 := ![1,0,2,3]
  let sign : Fin 4 → ℝ := ![-1,-1,1,1]
  2*(∑ i, sign i * F 0 i * F 1 (swap i)) +
    (∑ i, ∑ j, sign i * sign j * F i j * F (swap i) (swap j))/2

theorem maxwell_normal (e b u v w z : ℝ) :
    stressKL (field e b u v w z) = e^2 + b^2 := by
  simp [stressKL, field, Fin.sum_univ_succ]
  ring

/-- Pointwise compatibility of a Gaussian null frame and the canonical
area chart. The expansion and its derivative are computed by NullVariation.
These hypotheses spell out the transition between coordinate systems. -/
structure Compatible (D : ReducedData) (s ds dds : ℝ → ℝ) (x : ℝ)
    (m : MetricJet) (v : Speed) : Prop where
  mots : outgoingTrace m = 0
  speed : v.b = s x
  meridian : v.x = Real.sqrt (D.f x)*ds x
  azimuth : v.y = 0
  traceHess : v.xx + v.yy = AreaCoordinates.laplace (D.f x) (D.f' x) (ds x) (dds x)
  omegaX : omega m 2 = Real.sqrt (D.f x)*D.ωx x
  omegaAngle : omega m 3 = Real.sqrt (D.f x)*D.w x
  curvature : gauss m = AreaCoordinates.gauss (D.f x) (D.f' x)
    (deriv (fun t => AreaCoordinates.christoffel (D.f t) (D.f' t) .x .angle .angle) x)
  div : divOmega m = AreaCoordinates.divergence (D.f x) (D.f' x) (D.ωx x) (D.ωx' x)
  einstein : ∃ u v w z, einsteinKL m = -D.μ +
    stressKL (field (D.ψE' x) (D.ψB' x) u v w z) + D.S x

theorem variation (D : ReducedData) (s ds dds : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (m : MetricJet) (v : Speed) (a : Along m v.b)
    (c : Compatible D s ds dds x m v) :
    HasDerivAt (expansion v a).fn (D.redOp s ds dds x) 0 := by
  have h := outward_null_first_variation m v a c.mots
  obtain ⟨u,vv,w,z,he⟩ := c.einstein
  rw [maxwell_normal] at he
  rw [← AreaCoordinates.intrinsic_operator D s ds dds hx]
  convert h using 1
  rw [c.speed, c.meridian, c.azimuth, c.omegaX, c.omegaAngle, c.curvature, c.div, he,
    AreaCoordinates.normSq_eq _ _ _ (D.hf_pos _ hx).ne']
  have hs := Real.sq_sqrt (D.hf_pos _ hx).le
  dsimp [AreaCoordinates.inverseDiagonal]
  linear_combination c.traceHess +
    (-(2*D.ωx x*ds x) + s x*(D.ωx x ^ 2 + D.w x ^ 2))*hs

/-- Inputs are stable expansion germs in compatible charts. No reduced
supersolution or spectral estimate is assumed. Global existence of these
charts and the compatibility fields is a separate geometric step. -/
structure StableCharts extends ReducedData where
  s : ℝ → ℝ
  ds : ℝ → ℝ
  dds : ℝ → ℝ
  positive : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < s x
  first : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt s (ds x) x
  second : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt ds (dds x) x
  continuousSecond : ContinuousOn dds (Set.Icc (-1 : ℝ) 1)
  stable : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∃ (m : MetricJet) (v : Speed) (a : Along m v.b),
    Compatible toReducedData s ds dds x m v ∧ 0 ≤ deriv (expansion v a).fn 0

def StableCharts.toStable (D : StableCharts) : StableReducedData :=
  { D.toReducedData with
    lam := 0
    hlam := le_rfl
    φ := D.s
    φ' := D.ds
    φ'' := D.dds
    hφ_pos := D.positive
    hφ_deriv := D.first
    hφ'_deriv := D.second
    hφ''_cont := D.continuousSecond
    hsuper := by
     intro x hx
     obtain ⟨m,v,a,c,h⟩ := D.stable x hx
     rw [(variation _ _ _ _ hx m v a c).deriv] at h
     simpa using h}

theorem chart_inequality (D : StableCharts) (hμ : -1 < D.μ) :
    D.toReducedData.Jtot^2 + D.toReducedData.q^2 ≤
      (1+D.μ)*(1+D.μ/3) + (2/3:ℝ)*D.μ*D.toReducedData.q :=
  D.toStable.spin_charge_inequality hμ

/-- Physical normalization. J includes both the Komar and electromagnetic
contributions. chargeSq is the sum of the squared electric and magnetic charges. -/
theorem reduced_physical_inequality (D : StableReducedData) (area J chargeSq Λ : ℝ)
    (hA : 0 < area) (hΛ : Λ*area < 4*Real.pi)
    (hμ : D.μ = -(Λ*area)/(4*Real.pi))
    (hj : D.toReducedData.Jtot = 8*Real.pi*J/area)
    (hq : D.toReducedData.q = 4*Real.pi*chargeSq/area) :
    (8*Real.pi*J)^2 + (4*Real.pi*chargeSq)^2 ≤
      area^2*(1-Λ*area/(4*Real.pi))*(1-Λ*area/(12*Real.pi))
      -(2/3:ℝ)*Λ*area^2*chargeSq := by
  have hπ := Real.pi_pos
  have hμ' : -1 < D.μ := by
    rw [hμ, lt_div_iff₀ (by positivity)]
    linarith
  have h := mul_le_mul_of_nonneg_left (D.spin_charge_inequality hμ') (sq_nonneg area)
  rw [hμ,hj,hq] at h
  convert h using 1 <;> field_simp
  ring

/-- Physical normalization. J includes both the Komar and electromagnetic
contributions. chargeSq is the sum of the squared electric and magnetic charges. -/
theorem physical_inequality (D : StableCharts) (area J chargeSq Λ : ℝ)
    (hA : 0 < area) (hΛ : Λ*area < 4*Real.pi)
    (hμ : D.μ = -(Λ*area)/(4*Real.pi))
    (hj : D.toReducedData.Jtot = 8*Real.pi*J/area)
    (hq : D.toReducedData.q = 4*Real.pi*chargeSq/area) :
    (8*Real.pi*J)^2 + (4*Real.pi*chargeSq)^2 ≤
      area^2*(1-Λ*area/(4*Real.pi))*(1-Λ*area/(12*Real.pi))
      -(2/3:ℝ)*Λ*area^2*chargeSq :=
  reduced_physical_inequality D.toStable area J chargeSq Λ hA hΛ hμ hj hq

end KerrNewmanAdSMOTS.HorizonFrame
