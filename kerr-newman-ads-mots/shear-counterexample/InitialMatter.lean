import InitialConstraints

noncomputable section
namespace Treelabs.InitialConstraints
open Treelabs.AnalyticGerms Treelabs.Curvature Treelabs.SeedGeometry Treelabs.SeedCharts
open Treelabs.SpatialEinstein Treelabs.MaxwellStress Treelabs.Directions Treelabs.EvolutionProgram
open Treelabs.GaussianRicci Treelabs.EinsteinResidual Treelabs.GermConstraints Treelabs.SeedTime
open Treelabs.GaussianConstraints Treelabs.InitialRestriction Treelabs.VolumeDensity Filter
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 2200000

def electricField (n : Bool) (y : I → ℝ) := lift (slice n y .e) (joint_collar n y .e)
def magneticField (n : Bool) (y : I → ℝ) := lift (slice n y .b) (joint_collar n y .b)
private def matrix4 (a b c e : A) : Tensor2 :=
  !![-1,0,0,0; 0,1,0,0; 0,0,a,b; 0,0,c,e]
private def parallel (e f : A) : Tensor2 := !![0,-e,0,0; e,0,0,0; 0,0,0,f; 0,0,-f,0]

private theorem computed (q₁ q₂ q₃ q₄ a b c d e f : A) :
    let q := matrix4 q₁ q₂ q₃ q₄
    let v := matrix4 a b c d
    let F := parallel e f
    source q v F 0 0=e^2+(a*d-b*c)*f^2 ∧ ∀ j : Axis, source q v F 0 j.succ=0 := by
  have hh : half+half=1 := by change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
  let v := matrix4 a b c d
  let F := parallel e f
  have tr : normF v F = 2*(-e^2+(a*d-b*c)*f^2) := by
    norm_num [normF,pair,v,F,matrix4,parallel,Fin.sum_univ_four]; ring
  constructor
  · change 2*pair v F 0 0-half*(-1)*normF v F=_
    rw [tr]
    have p : pair v F 0 0=e^2 := by norm_num [pair,v,F,matrix4,parallel,Fin.sum_univ_four]; ring
    rw [p]; linear_combination (-e^2+(a*d-b*c)*f^2)*hh
  · intro j; fin_cases j <;> norm_num [source,pair,matrix4,parallel,Fin.sum_univ_four]

private theorem det_flux (n : Bool) (y : I → ℝ) :
    let u := data n y
    (u (.inv 1 1)*u (.inv 2 2)-u (.inv 1 2)*u (.inv 2 1))*u .volume^2=1 := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  have project : Tendsto (fun p : Event => p.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [project (initial_density n y),project (Treelabs.TimeGauge.initial_inverse n y)] with p hD hi
  let x := p.2
  let Q := initialMetric n y x
  let W : Matrix Axis Axis ℂ := Matrix.of fun i j => initial n y (.inv i j) x
  have eq : Q*W=1 := by
    apply Matrix.ext; intro i j
    simpa only [Q,W,x,initialMetric,Matrix.of_apply,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_three,
      TimeGauge.prod3,TimeGauge.delta3,MaxwellEvolution.tri] using hi i j
  have e := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_one] at e
  have dw : W.det = W 1 1*W 2 2-W 1 2*W 2 1 := by
    simp only [Matrix.det_fin_three,show W 0 0=1 from rfl,show W 0 1=0 from rfl,
      show W 0 2=0 from rfl,one_mul,zero_mul,add_zero,sub_zero]
  change (W 1 1*W 2 2-W 1 2*W 2 1)*(initial n y .volume x)^2=1
  rw [← dw,← show Q.det=(initial n y .volume x)^2 from hD,mul_comm]; exact e

private theorem split_data (n : Bool) (y : I → ℝ) :
    let u := data n y
    let q := metric u
    let v := inverse u
    SeedGeometry.block q=matrix4 (q 1 1) (q 1 2) (q 2 1) (q 2 2) ∧
    SeedGeometry.block v=matrix4 (v 1 1) (v 1 2) (v 2 1) (v 2 2) := by
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

private theorem split_form (n : Bool) (y : I → ℝ) :
    let u := data n y
    form u=parallel (electricField n y) (scalar (areaSign n)*u .volume*magneticField n y) := by
  let u := data n y
  let E := electricField n y
  let B := magneticField n y
  have unit : u .volume*u .invVolume=1 := by
    have e := congrArg restrict (volume_unit n y)
    rw [map_mul,map_one,seed_data,seed_data] at e
    exact e
  have ev : u (.electric 0) = u .volume*E := rfl
  have ez1 : u (.electric 1)=0 := rfl
  have ez2 : u (.electric 2)=0 := rfl
  have ts : temporal u 0= -E := by
    simp only [temporal,MaxwellEvolution.tri,ez1,ez2,mul_zero,add_zero,ev,show u (.metric 0 0)=1 from rfl,one_mul]
    rw [← mul_assoc,mul_comm (u .invVolume),unit,one_mul]
  have ta (i : I) : temporal u i.succ=0 := by
    have off : u (.metric i.succ 0)=0 := rfl
    simp only [temporal,MaxwellEvolution.tri,ez1,ez2,off,zero_mul,mul_zero,add_zero,neg_zero]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact ts
  · exact ta 0
  · exact ta 1
  · exact (congrArg Neg.neg ts).trans (neg_neg _)
  · rfl
  · rfl
  · rfl
  · exact (congrArg Neg.neg (ta 0)).trans neg_zero
  · rfl
  · rfl
  · rfl
  · exact (congrArg Neg.neg (ta 1)).trans neg_zero
  · rfl
  · rfl
  · rfl

/-- The spacelike unit normal measures E²+B² and zero matter momentum on
the whole initial collar. The angular magnetic component uses the signed
area density of the north or south chart. -/
theorem initial_maxwell_projections (n : Bool) (y : I → ℝ) :
    let u := data n y
    matter u 0 0=(electricField n y)^2+(magneticField n y)^2 ∧
      ∀ j : Axis, matter u 0 j.succ=0 := by
  let u := data n y
  let q := metric u
  let v := inverse u
  let e := electricField n y
  let b := magneticField n y
  let f := scalar (areaSign n)*u .volume*b
  obtain ⟨hq,hv⟩ := split_data n y
  have vs : (SeedGeometry.block v).transpose=SeedGeometry.block v := by
    have sm (a c : Axis) : v c a=v a c := by
      have h := congrArg restrict (congrArg (fun m : Spatial => m a c) (metric_facts n y).2.2.2.1)
      change restrict (state n y (.inv c a))=restrict (state n y (.inv a c)) at h
      rw [seed_data,seed_data] at h
      exact h
    exact block_sym _ (Matrix.ext sm)
  have sg : scalar (areaSign n)^2=1 := by
    cases n <;> change scalar ((_ : ℂ)^2)=scalar 1 <;> norm_num [areaSign]
  obtain ⟨e0,em⟩ := computed (q 1 1) (q 1 2) (q 2 1) (q 2 2) (v 1 1) (v 1 2) (v 2 1) (v 2 2) e f
  have entries (i j : Index) : matter u i j=source (matrix4 (q 1 1) (q 1 2) (q 2 1) (q 2 2))
      (matrix4 (v 1 1) (v 1 2) (v 2 1) (v 2 2)) (parallel e f) i j := by
    change stress (SeedGeometry.block q) (SeedGeometry.block v) (form u) i j=_
    rw [stress_eq _ _ _ vs,show SeedGeometry.block q=_ from hq,show SeedGeometry.block v=_ from hv,
      show form u=parallel e f from split_form n y]
  change matter u 0 0=e^2+b^2 ∧ _
  constructor
  · rw [entries,e0]
    have det : (v 1 1*v 2 2-v 1 2*v 2 1)*(u .volume)^2=1 := det_flux n y
    simp only [f,mul_pow,sg,one_mul,← mul_assoc,det]
  · exact fun j => (entries 0 j.succ).trans (em j)
/-- The remaining geometric collar identities, stated on the prescribed
three-dimensional initial data with all Maxwell sources evaluated. -/
theorem seed_field_equations_iff_collar_geometry (n : Bool) (y : I → ℝ) :
    (∀ a b : Index, let g := SeedGeometry.block (G n y); let v := SeedGeometry.block (V n y)
      ric v (loweredR g (connection g v)) a b =
        scalar (-3)*g a b+source g v (form (state n y)) a b) ↔
    let u := data n y
    let q := metric u
    let v := inverse u
    let m := mix u
    (v*intrinsic q v).trace+m.trace^2-(m*m).trace =
      2*scalar (-3)+2*((electricField n y)^2+(magneticField n y)^2) ∧
      ∀ j : Axis, momentum (spatialConn q v) m j=0 := by
  rw [seed_einstein_iff_collar]
  obtain ⟨energy,flux⟩ := initial_maxwell_projections n y
  dsimp only
  unfold hamiltonian momentumDefect
  rw [energy]
  simp only [flux,sub_zero]
  constructor <;> rintro ⟨h,m⟩ <;> refine ⟨?_,m⟩ <;> linear_combination h

/-- The trace assigned in the collar program equals the geometric trace
of the full spatial second fundamental form everywhere on the initial slice. -/
theorem initial_trace_second (n : Bool) (y : I → ℝ) :
    (mix (data n y)).trace = lift (slice n y .tau) (joint_collar n y .tau) := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  have project : Tendsto (fun p : Event => p.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [project (Treelabs.TimeGauge.initial_inverse n y)] with p hp
  let x := p.2
  let q := metric2 n y x
  let v := inv2 n y x
  let T := fun a b => (prescribed n y).tangential a b (cylinderMap x)
  let τ := slice n y .tau x
  let B := tangentK n y x
  have h1 : q 0 0*v 0 0 + q 0 1*v 1 0=1 := by
    have h := hp (1:Axis) (1:Axis)
    change 0*0+q 0 0*v 0 0+q 0 1*v 1 0=1 at h
    simpa only [zero_mul,zero_add] using h
  have h2 : q 1 0*v 0 1 + q 1 1*v 1 1=1 := by
    have h := hp (2:Axis) (2:Axis)
    change 0*0+q 1 0*v 0 1+q 1 1*v 1 1=1 at h
    simpa only [zero_mul,zero_add] using h
  have alg (s : ℂ) :
      v 0 0*(T 0 0+s*q 0 0) + v 0 1*(T 1 0+s*q 1 0) +
      (v 1 0*(T 0 1+s*q 0 1)+v 1 1*(T 1 1+s*q 1 1)) =
      v 0 0*T 0 0+v 0 1*T 1 0+(v 1 0*T 0 1+v 1 1*T 1 1)+2*s := by
    linear_combination s*h1+s*h2
  have tr : (v 0 0*B 0 0+v 0 1*B 1 0)+(v 1 0*B 0 1+v 1 1*B 1 1)=τ := by
    let h := v 0 0*T 0 0+v 0 1*T 1 0+(v 1 0*T 0 1+v 1 1*T 1 1)
    have eqn (a b : I) : B a b = T a b+(τ-h)/2*q a b := rfl
    simp only [eqn]; rw [alg]
    change h+2*((τ-h)/2)=τ; ring
  change (∑ i : Axis, ∑ j : Axis, initial n y (.inv i j) x*initial n y (.second j i) x)=τ
  simp only [Fin.sum_univ_three]
  change (1*0+0*_+0*_)+(0*_+v 0 0*B 0 0+v 0 1*B 1 0)+
    (0*_+v 1 0*B 0 1+v 1 1*B 1 1)=τ
  simpa only [zero_mul,mul_zero,zero_add] using tr
private theorem radial_density (n : Bool) (y : I → ℝ) :
    d (sp 0) (data n y .volume)=lift (slice n y .h) (joint_collar n y .h)*data n y .volume := by
  change d (sp 0) (lift _ _)=_
  rw [derivative_lift]
  apply Subtype.ext; apply Germ.coe_eq.mpr
  let U := Cauchy.canonical (prescribed n y) (seedCorner n y)
  obtain ⟨r,hr,ε,hε,u,hu,_,evo⟩ := seed_chart_collar n y
  subst u
  have proj : Tendsto (fun p : Event => p.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  have sx : Tendsto (fun x : X => x 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).continuousAt
  have ax : Tendsto angularMap (𝓝 0) (𝓝 0) := by simpa using angularMap.continuous.tendsto (0:X)
  have ha : AnalyticAt ℂ (vol n y) 0 := initial_analytic n y .volume
  filter_upwards [proj (sx (Metric.ball_mem_nhds _ hε)),proj (ax (Metric.ball_mem_nhds _ hr)),
    proj ha.eventually_analyticAt] with p hp hq han
  let x := p.2
  let z := angularMap x
  let dens := 4/(b (shift y z)^2)
  have hs : ‖x 0‖<ε := by simpa using hp
  have hz : ‖z‖<r := by simpa using hq
  have eqn : HasDerivAt (fun s => U s .z z) (U (x 0) .h z*U (x 0) .z z) (x 0) :=
    evo (x 0) hs .z z hz
  let line (s : ℂ) := x+s • Treelabs.TimeChart.axis 0
  have hl : HasDerivAt line (Treelabs.TimeChart.axis 0) 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℂ)).smul_const (Treelabs.TimeChart.axis 0)).const_add x
  have h0 : line 0 = x := by simp [line]
  have hh := han.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have va : angularMap (Treelabs.TimeChart.axis 0)=0 := by
    funext i; fin_cases i <;> simp [angularMap,Treelabs.TimeChart.axis]
  have he : (vol n y) ∘ line = fun s => U (x 0+s) .z z * dens := by
    funext s
    have ang : angularMap (line s)=z := by simp [line,map_add,map_smul,va,z]
    have rad : (line s) 0=x 0+s := by simp [line,Treelabs.TimeChart.axis]
    change U ((line s) 0) .z (angularMap (line s))*(4/(b (shift y (angularMap (line s)))^2))=_
    rw [ang,rad]
  have ht : HasDerivAt (fun s : ℂ => x 0+s) 1 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_add (x 0)
  have hv := (eqn.comp_of_eq 0 ht (add_zero _).symm).mul_const dens
  rw [he] at hh
  change fderiv ℂ (vol n y) x (Treelabs.TimeChart.axis 0)=U (x 0) .h z*(U (x 0) .z z*dens)
  exact hh.unique (by simpa [Function.comp_def,mul_assoc] using hv)

/-- The variable H is the true mean curvature of the radial leaves in
the three-dimensional metric used by the Hamiltonian constraint. -/
theorem initial_radial_mean (n : Bool) (y : I → ℝ) :
    let u := data n y
    half*(inverse u*derivativeMatrix (sp 0) (metric u)).trace = lift (slice n y .h) (joint_collar n y .h) := by
  let u := data n y
  let q := metric u
  let v := inverse u
  let ρ := u .volume
  let iv := u .invVolume
  let H := lift (slice n y .h) (joint_collar n y .h)
  have hi : q*v=1 := by
    apply Matrix.ext; intro i j
    have e := congrArg restrict (congrArg (fun M : Spatial => M i j) (metric_facts n y).2.2.1)
    change restrict (∑ k, state n y (.metric i k)*state n y (.inv k j))=restrict ((1:Spatial) i j) at e
    simp only [map_sum,map_mul,seed_data] at e
    have eq1 : restrict ((1:Spatial) i j) = (1:Spatial) i j := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    rw [eq1] at e; exact e
  have hd : q.det=ρ*ρ := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    have pr : Tendsto (fun p : Event => p.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
    filter_upwards [pr (initial_density n y)] with p h
    exact (show (initialMetric n y p.2).det=(initial n y .volume p.2)^2 from h).trans (pow_two _)
  have un : ρ*iv=1 := by
    have e := congrArg restrict (volume_unit n y)
    rw [map_mul,map_one,seed_data,seed_data] at e; exact e
  let t := (v*derivativeMatrix (sp 0) q).trace
  have e := congrArg (d (sp 0)) hd
  rw [jacobi _ q v hi,hd,d_mul,show d (sp 0) ρ=H*ρ from radial_density n y] at e
  change (ρ*ρ)*t=H*ρ*ρ+ρ*(H*ρ) at e
  have one : half+half=1 := by change scalar ((1/2:ℂ)+1/2)=scalar 1; norm_num
  change half*t=H
  calc half*t=(ρ*iv)^2*(half*t) := by rw [un,one_pow,one_mul]
       _ = (half+half)*(ρ*iv)^2*H := by linear_combination half*iv^2*e
       _ = H := by rw [one,un,one_pow,one_mul,one_mul]
end Treelabs.InitialConstraints
