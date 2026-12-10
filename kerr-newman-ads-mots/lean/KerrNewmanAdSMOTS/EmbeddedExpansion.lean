module
public import KerrNewmanAdSMOTS.EmbeddedTube

/-! In arbitrary ambient coordinates, evaluate the covariant derivative of
the outgoing normal by the Koszul formula. Its trace on the embedded
cuts is the expansion used in the local focusing calculation. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.EmbeddedTube.Surface
open Filter Real TubeMetric TubeDifferential TubeNormal TubeBound
open scoped Topology ContDiff
variable (S : EmbeddedTube.Surface)

def acceleration (i j : Nat) (p : V) := vec (vec S.tube j) i p
def metricDerivative (i j k : Nat) (p : V) :=
  fderiv ℝ S.ambient (S.tube p) (vec S.tube i p) (vec S.tube j p) (vec S.tube k p)

/-- Ambient metric contraction of the covariant derivative of the j-th
chart vector in direction i with the k-th chart vector. -/
def connection (i j k : Nat) (p : V) :=
  S.ambient (S.tube p) (S.acceleration i j p) (vec S.tube k p) +
    (S.metricDerivative i j k p + S.metricDerivative j i k p - S.metricDerivative k i j p)/2

private theorem derivative_vec {p : V} (reg : ContDiffAt ℝ 3 S.tube p) (i j : Nat) :
    S.acceleration i j p=fderiv ℝ (fderiv ℝ S.tube) p (axis i) (axis j) := by
  have h := (reg.fderiv_right (by decide : 2+1 ≤ (3:ℕ∞ω))).differentiableAt (by decide)
  unfold acceleration vec
  rw [fderiv_clm_apply h (differentiableAt_const _)]; simp

private theorem accelerations {p : V} (reg : ContDiffAt ℝ 3 S.tube p) (i j : Nat) :
    S.acceleration i j p=S.acceleration j i p := by
  rw [S.derivative_vec reg,S.derivative_vec reg]
  exact reg.isSymmSndFDerivAt (by simp; decide) _ _

private theorem component_deriv {p : V} (reg : ContDiffAt ℝ 3 S.tube p)
    (hg : DifferentiableAt ℝ S.ambient (S.tube p)) (i j k : Nat) :
    coordD (S.component j k) i p = S.metricDerivative i j k p+
      S.ambient (S.tube p) (S.acceleration i j p) (vec S.tube k p)+
      S.ambient (S.tube p) (vec S.tube j p) (S.acceleration i k p) := by
  have u (m : Nat) : DifferentiableAt ℝ (vec S.tube m) p :=
    ((reg.fderiv_right (by decide : 2+1 ≤ (3:ℕ∞ω))).clm_apply contDiffAt_const).differentiableAt (by decide)
  have h := (((hg.hasFDerivAt.comp p (reg.differentiableAt (by decide)).hasFDerivAt).clm_apply
    (u j).hasFDerivAt).clm_apply (u k).hasFDerivAt).fderiv
  unfold coordD
  change fderiv ℝ (fun t => ((S.ambient ∘ S.tube) t) (vec S.tube j t) (vec S.tube k t)) p (axis i)=_
  rw [h]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Function.comp_apply,
    metricDerivative,acceleration,vec]
  abel

private theorem ambient_near :
    ∀ᶠ p in 𝓝 (0:V), ContDiffAt ℝ 3 S.tube p ∧ DifferentiableAt ℝ S.ambient (S.tube p) ∧
      ∀ a b, S.ambient (S.tube p) a b=S.ambient (S.tube p) b a := by
  have ht : Tendsto S.tube (𝓝 0) (𝓝 (S.X 0)) := by rw [← S.tube_center]; exact S.tube_reg.continuousAt
  filter_upwards [S.tube_reg.eventually (by decide),ht.eventually (S.metricReg.eventually (by decide)),
    ht.eventually S.symmetric] with p r g sy
  exact ⟨r,g.differentiableAt (by decide),sy⟩

private theorem components_agree (i j : Nat) : S.metric.g i j =ᶠ[𝓝 0] S.component i j := by
  filter_upwards [S.ambient_near] with p h
  change S.component (min i j) (max i j) p=_
  by_cases ij : i≤j
  · rw [min_eq_left ij,max_eq_right ij]
  · rw [min_eq_right (le_of_not_ge ij),max_eq_left (le_of_not_ge ij)]
    exact h.2.2 _ _

/-- Naturality of the first-kind Christoffel symbols under this chart. -/
theorem koszul (i j k : Nat) : S.connection i j k =ᶠ[𝓝 0] fun p =>
    (coordD (S.metric.g j k) i p+coordD (S.metric.g i k) j p-coordD (S.metric.g i j) k p)/2 := by
  filter_upwards [S.ambient_near,(S.components_agree j k).eventuallyEq_nhds,
    (S.components_agree i k).eventuallyEq_nhds,(S.components_agree i j).eventuallyEq_nhds] with p h a b c
  rw [partial_congr a,partial_congr b,partial_congr c,S.component_deriv h.1 h.2.1,
    S.component_deriv h.1 h.2.1,S.component_deriv h.1 h.2.1]
  unfold connection
  rw [S.accelerations h.1 j i,S.accelerations h.1 k i,S.accelerations h.1 k j,
    h.2.2 (vec S.tube j p) (S.acceleration i k p)]
  ring

/-- The trace of the ambient covariant derivative on the deformed cut. -/
def expansion (t : ℝ) :=
  let p := ray 1 t
  let q := S.metric.q
  (q 3 3 t*S.connection 2 0 2 p-q 2 3 t*(S.connection 2 0 3 p+S.connection 3 0 2 p)+
    q 2 2 t*S.connection 3 0 3 p)/(q 2 2 t*q 3 3 t-(q 2 3 t)^2)

private theorem ray_near (i : Nat) : Tendsto (ray i) (𝓝 0) (𝓝 0) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (axis i)
  change Tendsto L (𝓝 0) (𝓝 0)
  simpa only [map_zero] using (L.continuous.continuousAt (x:=0)).tendsto

private theorem zero_partial (i j : Nat) (hi : 1≤ i) (hj : j≠1) :
    ∀ᶠ t in 𝓝 (0:ℝ), coordD (S.metric.g 0 j) i (ray 1 t)=0 := by
  have reg := S.metric.regular 0 j
  have zn := S.metric.normal j hj
  have fixed (t : ℝ) : proj 1 (ray 1 t)=ray 1 t := by simp [ray,proj_axis (by decide : 1≤1)]
  filter_upwards [(ray_near 1).eventually (reg.eventually (by decide)),
    (ray_near 1).eventually zn.eventuallyEq_nhds] with t r z
  have d := partial_proj (p:=ray 1 t) hi (f:=S.metric.component 0 j)
    (show DifferentiableAt ℝ _ _ by rw [fixed]; exact r.differentiableAt (by decide))
  rw [fixed,partial_congr z] at d
  simpa [Metric.g,coordD] using d.symm

private theorem form_on_cut (i j : Nat) (hi : 2≤ i) (hj : 2≤ j) :
    ∀ᶠ t in 𝓝 (0:ℝ), S.connection i 0 j (ray 1 t)=(S.metric.bv i j t)/2 := by
  filter_upwards [(ray_near 1).eventually (S.koszul i 0 j),S.zero_partial i j (by omega) (by omega),
    S.zero_partial j i (by omega) (by omega)] with t h d e
  have eq : S.metric.g i 0=S.metric.g 0 i := by simp [Metric.g]
  simp only [eq,d,e,zero_add,sub_zero] at h
  exact h

theorem expansion_eq : S.expansion =ᶠ[𝓝 0] S.metric.theta := by
  filter_upwards [S.form_on_cut 2 2 (by decide) (by decide), S.form_on_cut 2 3 (by decide) (by decide),
    S.form_on_cut 3 2 (by decide) (by decide), S.form_on_cut 3 3 (by decide) (by decide)] with t a b c d
  have m : S.metric.bv 3 2=S.metric.bv 2 3 := rfl
  dsimp only [expansion,Metric.theta]
  rw [a,b,c,d,m]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def normalRotation (i : Nat) (p : V) := S.connection i 0 1 p / S.metric.g 0 1 p

theorem rotation_eq (i : Nat) : S.normalRotation i =ᶠ[𝓝 0] S.metric.rotation i := by
  filter_upwards [S.koszul i 0 1] with p eq
  simp only [normalRotation,eq,Metric.rotation,Metric.g,min_comm i 1,max_comm i 1,
    min_comm i 0,max_comm i 0]
  ring

end KerrNewmanAdSMOTS.EmbeddedTube.Surface
