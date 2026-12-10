import Reality
import SeedCollar
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Nagumo Treelabs.Cauchy Treelabs.CollarProgram
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

private theorem zeroPair (z : Point) : ((0:ℂ),star z) = star ((0:ℂ),z) :=
  Prod.ext (star_zero ℂ).symm rfl
private theorem star_pair (p : Cylinder) : (star p).1 = star p.1 ∧ (star p).2 = star p.2 := ⟨rfl,rfl⟩
private theorem rmetric (p : Cylinder) (i j : I) : metric (star p) i j = star (metric p i j) := by
  by_cases hij : i=j <;> simp [hij,metric,b,t,ident,star_mul',star_div₀,star_pair,Pi.star_apply]
private theorem rh (i j : I) : Reflects (fun z => h z i j) := by
  intro z; change metric (0,star z) i j = _; rw [zeroPair]; exact rmetric _ _ _
private theorem rlatitude (north : Bool) : Reflects (latitude north) := by
  intro z; cases north <;> simp [latitude,b,t,star_div₀,star_mul',Pi.star_apply]
private theorem rinverse {E : Type} [Star E] (g : E → Tensor)
    (h : ∀ i j, Reflects (fun p => g p i j)) (i j : I) : Reflects (fun p => inverse (g p) i j) := by
  intro p; unfold inverse det
  split_ifs <;> simp [h,star_div₀,star_mul']
private theorem rproduct {E : Type} [Star E] (a b : E → Tensor)
    (ha : ∀ i j, Reflects (fun p => a p i j)) (hb : ∀ i j, Reflects (fun p => b p i j))
    (i j : I) : Reflects (fun p => prod2 (a p) (b p) i j) := by
  intro p; simp [prod2,tr2,ha,hb,star_mul']

private theorem reflectSeed (n : Bool) :
    (∀ i j, Reflects (fun z => areaSecond n z i j)) ∧
    (∀ i j, Reflects (fun z => extrinsic n z i j)) ∧
    (∀ i, Reflects (fun z => normalConnection n z i)) ∧
    Reflects (electric n) ∧ Reflects (magnetic n) := by
  have hi := rinverse h rh
  have hS (n : Bool) (i j : I) : Reflects (fun z => shear n z i j) := by
    intro z
    simp [shear,tr2,reflects_angular _ (rlatitude n),hi,rh,star_mul',star_div₀]
  have hI (i j : I) : Reflects (fun z => ingoing z i j) := by
    intro z; simp [ingoing,hS true i j z]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j z; simp [areaSecond,hS n i j z,hI i j z,star_div₀]
  · intro i j z; simp [extrinsic,hS n i j z,hI i j z,star_div₀]
  · intro i z; simp [normalConnection]
  · intro z; simp [electric]
  · intro z; simp [magnetic]

private theorem rshift (y : I → ℝ) (z : Point) : shift y (star z) = star (shift y z) := by
  funext i; simp [shift,embed,Pi.star_apply]
private theorem rfree (h0 D0 : Point → Tensor)
    (hh : ∀ i j, Reflects (fun z => h0 z i j)) (hD : ∀ i j, Reflects (fun z => D0 z i j))
    (i j : I) : Reflects (fun p => freeMetric h0 D0 p i j) := by
  intro p
  fin_cases j <;> simp [freeMetric,prod2,tr2,ident,det,star_pair,hh,hD,star_mul',star_div₀]
private theorem rtang {F : JField} (hF : Reflects F) (i : I) : Reflects (tangD i F) :=
  reflects_derivative _ _ (Prod.ext (star_zero ℂ) (axis_real i)) hF
private theorem rrad {F : JField} (hF : Reflects F) : Reflects (radialD F) :=
  reflects_derivative _ _ (Prod.ext (star_one ℂ) (star_zero Point)) hF

def ReflectedBackground (d : Background) :=
  (∀ i j, Reflects (d.metric i j)) ∧ (∀ i j, Reflects (d.inv i j)) ∧
  (∀ k i j, Reflects (d.conn k i j)) ∧ Reflects d.scalar ∧
  (∀ i j, Reflects (d.velocity i j)) ∧ ∀ i j, Reflects (d.tangential i j)

theorem real_seed_inputs (n : Bool) (y : I → ℝ) :
    ReflectedBackground (prescribed n y) ∧ ∀ i, Reflects (seedCorner n y i) := by
  obtain ⟨hA,hT,hw,he,hb⟩ := reflectSeed n
  have hAm := rproduct _ _ (rinverse h rh) hA
  have hTm := rproduct _ _ (rinverse h rh) hT
  have hD (i j : I) : Reflects (fun z => freeVelocity n z i j) := by
    intro z; by_cases heq : i=j <;> simp [heq,freeVelocity,trace,hAm,ident,star_div₀,star_mul']
  let g := freeMetric (fun z => h (shift y z)) (fun z => freeVelocity n (shift y z))
  have hg (i j : I) : Reflects (fun p => g p i j) :=
    rfree _ _ (fun a b z => by simpa only [rshift] using rh a b (shift y z))
      (fun a b z => by simpa only [rshift] using hD a b (shift y z)) i j
  have hi := rinverse g hg
  have hΓ (k a b : I) : Reflects (fun p => ga g p k a b) := by
    intro p; simp [ga,tr2,hi,rtang (hg _ _),star_mul',star_div₀]
  constructor
  · refine ⟨hg,hi,hΓ,?_,?_,?_⟩
    · change Reflects (leafScalar g)
      intro p; simp [leafScalar,tr2,hi,rtang (hΓ _ _ _),hΓ,star_mul']
    · intro i j p
      change tr2 (fun k => inverse (g (star p)) i k * radialD (fun q => g q k j) (star p))/2 = star (tr2 (fun k => inverse (g p) i k * radialD (fun q => g q k j) p)/2)
      simp [tr2,hi,rrad (hg _ _),star_mul',star_div₀]
    · intro i j p
      exact (congrArg (fun w => extrinsic n w i j) (rshift y p.2)).trans (hT i j _)
  · intro i z
    cases i <;> simp [seedCorner,rshift,trace,hAm,hTm,hw,he,hb]
def RealLeaves (p : Expr) := ∀ f ∈ leaves p, Reflects f
private theorem rconst (c : ℝ) : RealLeaves (Expr.num c) := by
  intro f hf
  obtain rfl : f = fun _ => (c:ℂ) := Finset.mem_singleton.mp hf
  intro z; simp
private theorem rfield (f : Series) : RealLeaves (.known f) ↔ Reflects f := by simp [RealLeaves,leaves]
private theorem rvar (i : Slot) : RealLeaves (.var i) := by simp [RealLeaves,leaves]
private theorem rneg (p : Expr) : RealLeaves (-p) ↔ RealLeaves p := Iff.rfl
private theorem rdx (i : Axis) (p : Expr) : RealLeaves (.dx i p) ↔ RealLeaves p := Iff.rfl
private theorem radd (p q : Expr) : RealLeaves (p+q) ↔ RealLeaves p ∧ RealLeaves q := by
  classical
  change (∀ f ∈ leaves p ∪ leaves q, _) ↔ _
  simp [RealLeaves,Finset.mem_union,or_imp,forall_and]
private theorem rsub (p q : Expr) : RealLeaves (p-q) ↔ RealLeaves p ∧ RealLeaves q := radd p (-q)
private theorem rmul (p q : Expr) : RealLeaves (p*q) ↔ RealLeaves p ∧ RealLeaves q := radd p q
attribute [local simp] rconst rfield rvar rneg rdx radd rsub rmul

theorem rhs_reflects (d : Background) (h : ReflectedBackground d) (i : Slot) :
    RealLeaves (rhs d i) := by
  obtain ⟨hm,hi,hc,hR,hV,hT⟩ := h
  have hr (a b) : RealLeaves (System.raised ops (fields d) a b) := by simp [System.raised,ops,fields,hi]
  have hA (a b) : RealLeaves (System.mixedA ops (fields d) a b) := by
    simp [System.mixedA,System.half,System.delta,ops,fields,hV]
  have hT' (a b) : RealLeaves (System.mixedT ops (fields d) a b) := by
    simp [System.mixedT,System.baseT,System.sum2,System.half,System.delta,ops,fields,System.raised,hi,hT]
  have hg (k a b) : RealLeaves (System.gamma ops (fields d) k a b) := by
    simp [System.gamma,System.sum2,System.delta,ops,fields,hc,hm,hi]
  simp only [ops,fields] at hr hA hT' hg
  cases i <;> simp [rhs,System.rhs,System.lapHat,System.divW,System.divT,System.wNorm,
    System.pairTrace,System.sum2,hA,hT',hg,hr,System.half,ops,fields,hR,hi,hc]


theorem embed_fixed (x : I → ℝ) : star (embed x) = embed x := by
  funext i
  simp [embed,Pi.star_apply]

/-- The canonical chart solution is real on the physical slice. -/
theorem seed_real_slice (north : Bool) (y x : I → ℝ) (t : ℝ) (i : Slot) :
    (canonical (prescribed north y) (seedCorner north y) t i (embed x)).im = 0 := by
  obtain ⟨hd,hi⟩ := real_seed_inputs north y
  have e := canonical_reflects _ _ hi (rhs_reflects _ hd) (t:ℂ) i (embed x)
  rw [embed_fixed,show star (t:ℂ) = (t:ℂ) by simp] at e
  exact Complex.conj_eq_iff_im.mp e.symm

/-- Two-sided normal evolution of the real restrictions at every regular
chart center. Its right hand side uses the analytic extensions whose values
and coordinate derivatives determine those real restrictions. -/
theorem real_seed_chart_collar (north : Bool) (y : I → ℝ) :
    let U := canonical (prescribed north y) (seedCorner north y)
    ∃ r > 0, ∃ ε > 0,
      (∀ i x, ‖embed x‖ < r → U 0 i (embed x) = seedCorner north y i (embed x)) ∧
      (∀ t : ℝ, ∀ i x, (U t i (embed x)).im = 0) ∧
      ∀ t : ℝ, |t| < ε → ∀ i x, ‖embed x‖ < r →
        HasDerivAt (fun s : ℝ => (U s i (embed x)).re)
          ((lookup id (U t) t (rhs (prescribed north y) i) (embed x)).re) t := by
  dsimp only
  obtain ⟨r,hr,ε,hε,u,hu,hi,hd⟩ := seed_chart_collar north y
  subst u
  refine ⟨r,hr,ε,hε,fun i x hx => hi i (embed x) hx,
    fun t i x => seed_real_slice north y x t i,?_⟩
  intro t ht i x hx
  exact (hd (t:ℂ) (by simpa using ht) i (embed x) hx).real_of_complex
end Treelabs.SeedCharts
