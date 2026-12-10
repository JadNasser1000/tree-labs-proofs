module
public import KerrNewmanAdSMOTS.TubeNormal
public import KerrNewmanAdSMOTS.TubeBound
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A chart of the ambient spacetime constructed from a parametrized
surface and its normalized null normals. The local inverse follows
from the inverse function theorem applied to the actual chart map. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.EmbeddedTube
open Filter Real TubeDifferential TubeNormal
open scoped Topology ContDiff
def vec (f : V → V) (i : Nat) (p : V) := fderiv ℝ f p (axis i)

private theorem proj_apply (n : Nat) (p : V) (i : Fin 4) :
    proj n p i=if i.val<n then 0 else p i := by
  change (if i.val<n then (0:V →L[ℝ] ℝ) else ContinuousLinearMap.proj i) p=_
  split_ifs <;> rfl

private theorem nested {j k : Nat} (p : V) :
    proj j (proj k p)=proj (max j k) p := by
  funext i; simp only [proj_apply,lt_max_iff]; split_ifs <;> first | rfl | omega

private theorem drop_axis {i j : Nat} (h : i<j) : proj j (axis i)=0 := by
  funext u; simp only [proj_apply,axis,Pi.zero_apply]; split_ifs <;> first | rfl | omega

private theorem tends (i : Nat) : Tendsto (proj i) (𝓝 0) (𝓝 0) := by
  simpa only [map_zero] using ((proj i).continuous.continuousAt (x:=0)).tendsto

def extend (i : Fin 4) (f n : V → V) (p : V) :=
  f (proj (i.val+1) p)+p i • n (proj (i.val+1) p)

private theorem extend_reg {i : Fin 4} {f n : V → V} {o : ℕ∞ω}
    (hf : ContDiffAt ℝ o f 0) (hn : ContDiffAt ℝ o n 0) : ContDiffAt ℝ o (extend i f n) 0 := by
  let P := proj (i.val+1)
  have hF : ContDiffAt ℝ o f (P 0) := by simpa only [map_zero] using hf
  have hN : ContDiffAt ℝ o n (P 0) := by simpa only [map_zero] using hn
  let e : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (hF.comp 0 P.contDiff.contDiffAt).add
    (e.contDiff.contDiffAt.smul (hN.comp 0 P.contDiff.contDiffAt))

private theorem extend_at (i : Fin 4) (f n : V → V) (p : V) :
    extend i f n (proj (i.val+1) p)=f (proj (i.val+1) p) := by
  simp [extend,nested,proj_apply]

private theorem extend_vec {i : Fin 4} {f n : V → V} {p : V} (j : Nat)
    (hf : DifferentiableAt ℝ f (proj (i.val+1) p)) (hn : DifferentiableAt ℝ n (proj (i.val+1) p))
    (hj : i.val≤j) :
    vec (extend i f n) j (proj (i.val+1) p)=
    if i.val=j then n (proj (i.val+1) p) else vec f j (proj (i.val+1) p) := by
  let P := proj (i.val+1)
  have fixp : P (P p)=P p := by simp [P,nested]
  have hf' := (show HasFDerivAt f (fderiv ℝ f (P p)) (P (P p)) by rw [fixp]; exact hf.hasFDerivAt).comp (P p) P.hasFDerivAt
  have hn' := (show HasFDerivAt n (fderiv ℝ n (P p)) (P (P p)) by rw [fixp]; exact hn.hasFDerivAt).comp (P p) P.hasFDerivAt
  let e : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have diff := hf'.add (e.hasFDerivAt.smul hn')
  change fderiv ℝ (f ∘ P + (⇑e) • (n ∘ P)) (P p) (axis j)=_
  rw [diff.fderiv]
  have vanish : e (P p)=0 := by simp [e,P,proj_apply]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    vanish,zero_smul,zero_add,Function.comp_apply,fixp]
  change fderiv ℝ f (P p) (P (axis j)) + (axis j i) • n (P p)=_
  split_ifs with eq
  · subst j; rw [show P (axis i.val)=0 from drop_axis (by omega)]; simp [axis,P]
  · rw [show P (axis j)=axis j from proj_axis (by omega)]; simp [axis,eq,vec,P]

private theorem vec_reg {f : V → V} {o : ℕ∞ω} (hf : ContDiffAt ℝ (o+1) f 0) (i : Nat) :
    ContDiffAt ℝ o (vec f i) 0 :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

structure Surface where
  ambient : V → Form
  X : V → V
  k : V → V
  l : V → V
  h : ℝ → ℝ
  b : ℝ → ℝ
  metricReg : ContDiffAt ℝ 4 ambient (X 0)
  surfaceReg : ContDiffAt ℝ 4 X 0
  outgoingReg : ContDiffAt ℝ 4 k 0
  incomingReg : ContDiffAt ℝ 4 l 0
  profileReg : ContDiffAt ℝ 4 h 0
  lapseReg : ContDiffAt ℝ 4 b 0
  profileUnit : h 0=1
  lapseUnit : b 0=1
  symmetric : ∀ᶠ z in 𝓝 (X 0), ∀ a c, ambient z a c=ambient z c a
  frame : ∀ᶠ p in 𝓝 (0:V), let q := proj 2 p
    Frame (ambient (X q)) (vec X 2 q) (vec X 3 q) (k q) (l q)
  induced : ∀ᶠ p in 𝓝 (0:V), let q := proj 2 p
    let g := ambient (X q); let u := vec X 2 q; let w := vec X 3 q
    g u u=(h (p 2))⁻¹ ∧ g u w=0 ∧ g w w=h (p 2)

namespace Surface
variable (S : Surface)
def velocity (p : V) := (-S.b (p 2)) • S.l p
def cuts := extend 1 S.X S.velocity
def field (p : V) := S.ambient (S.cuts p)
def tangent (i : Nat) := vec S.cuts i
def normal (p : V) := outgoing (S.field p) (S.tangent 2 p) (S.tangent 3 p)
  (S.k (proj 2 p)) (S.l (proj 2 p))
def tube := extend 0 S.cuts S.normal

private theorem velocity_reg : ContDiffAt ℝ 4 S.velocity 0 :=
  by
    let e : V →L[ℝ] ℝ := ContinuousLinearMap.proj 2
    exact (S.lapseReg.comp 0 e.contDiff.contDiffAt).neg.smul S.incomingReg
theorem cuts_reg : ContDiffAt ℝ 4 S.cuts 0 := extend_reg S.surfaceReg S.velocity_reg

theorem central_vec (i : Nat) (hi : 1 ≤ i) :
    ∀ᶠ p in 𝓝 (0:V), vec S.cuts i (proj 2 p)=
      if 1=i then S.velocity (proj 2 p) else vec S.X i (proj 2 p) := by
  filter_upwards [(tends 2).eventually (S.surfaceReg.eventually (by decide)),
    (tends 2).eventually (S.velocity_reg.eventually (by decide))] with p hx hv
  exact extend_vec (i:=1) i (hx.differentiableAt (by decide)) (hv.differentiableAt (by decide)) hi

theorem cuts_leaf (p : V) : S.cuts (proj 2 p)=S.X (proj 2 p) :=
  extend_at 1 S.X S.velocity p

private theorem tangent_leaf :
    ∀ᶠ p in 𝓝 (0:V), S.tangent 2 (proj 2 p)=vec S.X 2 (proj 2 p) ∧
      S.tangent 3 (proj 2 p)=vec S.X 3 (proj 2 p) := by
  filter_upwards [S.central_vec 2 (by decide),S.central_vec 3 (by decide)] with p h1 h2
  exact ⟨h1,h2⟩

theorem normal_info :
    ContDiffAt ℝ 3 S.normal 0 ∧ S.normal 0=S.k 0 ∧
      ∀ᶠ p in 𝓝 (0:V), S.field p (S.normal p) (S.normal p)=0 ∧
        S.field p (S.tangent 2 p) (S.normal p)=0 ∧ S.field p (S.tangent 3 p) (S.normal p)=0 := by
  have cy : S.cuts 0=S.X 0 := by simpa only [map_zero] using S.cuts_leaf 0
  have rf : ContDiffAt ℝ 3 S.field 0 :=
    (show ContDiffAt ℝ 3 S.ambient (S.cuts 0) by rw [cy]; exact S.metricReg.of_le (by decide)).comp 0 (S.cuts_reg.of_le (by decide))
  have sym := S.cuts_reg.continuousAt.tendsto.eventually (cy.symm ▸ S.symmetric)
  have ta := S.tangent_leaf.self_of_nhds
  have fr := S.frame.self_of_nhds
  simp only [map_zero] at fr ta
  have frame0 : Frame (S.field 0) (S.tangent 2 0) (S.tangent 3 0) (S.k (proj 2 0)) (S.l (proj 2 0)) := by
    simpa only [field,cy,ta.1,ta.2,map_zero] using fr
  have rk : ContDiffAt ℝ 3 S.k (proj 2 0) := by rw [map_zero]; exact S.outgoingReg.of_le (by decide)
  have rl : ContDiffAt ℝ 3 S.l (proj 2 0) := by rw [map_zero]; exact S.incomingReg.of_le (by decide)
  have regK := rk.comp 0 (proj 2).contDiff.contDiffAt
  have regL := rl.comp 0 (proj 2).contDiff.contDiffAt
  unfold normal tangent
  simpa only [Function.comp_apply,map_zero] using
    continuation rf (vec_reg (o:=3) S.cuts_reg 2) (vec_reg (o:=3) S.cuts_reg 3) regK regL sym frame0

theorem tube_reg : ContDiffAt ℝ 3 S.tube 0 := extend_reg (S.cuts_reg.of_le (by decide)) S.normal_info.1

theorem normal_leaf : ∀ᶠ p in 𝓝 (0:V), S.normal (proj 2 p)=S.k (proj 2 p) := by
  filter_upwards [S.frame,S.tangent_leaf] with p f t
  unfold normal; rw [t.1,t.2,field,S.cuts_leaf,nested,max_self]
  exact outgoing_fixed _ _ _ _ _ f.uk f.wk f.kk

def component (i j : Nat) (p : V) :=
  S.ambient (S.tube p) (vec S.tube i p) (vec S.tube j p)

theorem tube_sheet (p : V) : S.tube (proj 1 p)=S.cuts (proj 1 p) :=
  extend_at 0 S.cuts S.normal p

theorem tube_center : S.tube 0=S.X 0 := by
  have t := S.tube_sheet 0
  have c := S.cuts_leaf 0
  simp only [map_zero] at t c; exact t.trans c

theorem component_reg (i j : Nat) : ContDiffAt ℝ 2 (S.component i j) 0 := by
  have hg : ContDiffAt ℝ 2 S.ambient (S.tube 0) := by rw [S.tube_center]; exact S.metricReg.of_le (by decide)
  exact (((hg.comp 0 (S.tube_reg.of_le (by decide))).clm_apply (vec_reg (o:=2) S.tube_reg i)).clm_apply
    (vec_reg (o:=2) S.tube_reg j))

theorem tube_vec (i : Nat) : ∀ᶠ p in 𝓝 (0:V), vec S.tube i (proj 1 p)=
    if 0=i then S.normal (proj 1 p) else S.tangent i (proj 1 p) := by
  filter_upwards [(tends 1).eventually (S.cuts_reg.eventually (by decide)),
    (tends 1).eventually (S.normal_info.1.eventually (by decide))] with p hc hn
  exact extend_vec (i:=0) i (hc.differentiableAt (by decide)) (hn.differentiableAt (by decide)) (Nat.zero_le _)

private theorem high_vec {f : V → V} {i : Nat} (hi : 4 ≤ i) (p : V) : vec f i p=0 := by
  have zero : axis i=0 := by funext u; simp [axis,show u.val≠i by omega]
  simp [vec,zero]

theorem normal_components (j : Nat) (hj : j≠1) :
    (S.component 0 j ∘ proj 1) =ᶠ[𝓝 0] (fun _ => 0) := by
  by_cases high : 4≤j
  · exact Eventually.of_forall (fun p => by simp [component,high_vec high])
  have sym := S.cuts_reg.continuousAt.tendsto.eventually
    (show ∀ᶠ p in 𝓝 (S.cuts 0), ∀ a b, S.ambient p a b=S.ambient p b a by
      simpa only [map_zero] using (show ∀ᶠ p in 𝓝 (S.cuts (proj 2 0)), _ by rw [S.cuts_leaf,map_zero]; exact S.symmetric))
  filter_upwards [S.tube_vec 0,S.tube_vec j,(tends 1).eventually S.normal_info.2.2,
    (tends 1).eventually sym] with p k v n sy
  change S.ambient _ _ _=0
  rw [S.tube_sheet,k,v]
  have cases : j=0 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl
  · exact n.1
  · exact (sy _ _).trans n.2.1
  · exact (sy _ _).trans n.2.2

def frameVec (i : Nat) (q : V) := if i=0 then S.k q else if i=1 then S.velocity q else vec S.X i q

theorem tube_vec_leaf (i : Nat) : ∀ᶠ p in 𝓝 (0:V),
    vec S.tube i (proj 2 p)=S.frameVec i (proj 2 p) := by
  have tv := (tends 2).eventually (S.tube_vec i)
  simp only [nested,show max 1 2=2 by decide] at tv
  by_cases h : i=0
  · subst i; filter_upwards [tv,S.normal_leaf] with p v k; exact v.trans k
  · filter_upwards [tv,S.central_vec i (by omega)] with p v c
    simpa only [frameVec,ne_comm.mp h,h,ite_false,eq_comm] using
      (show vec S.tube i (proj 2 p)=_ from (by simpa only [ne_comm.mp h,ite_false] using v :
          vec S.tube i (proj 2 p)=S.tangent i (proj 2 p))).trans c

theorem tube_leaf (p : V) : S.tube (proj 2 p)=S.X (proj 2 p) := by
  have eq := S.tube_sheet (proj 2 p)
  simp only [nested,show max 1 2=2 by decide] at eq
  exact eq.trans (S.cuts_leaf p)

theorem vector_at_center (i : Nat) : vec S.tube i 0=S.frameVec i 0 := by
  simpa only [map_zero] using (S.tube_vec_leaf i).self_of_nhds

theorem central_components (i j : Nat) (ij : i≤j) :
    (S.component i j ∘ proj 2) =ᶠ[𝓝 0] (fun p : V => TubeMetric.leaf S.h S.b i j (p 2)) := by
  by_cases high : 4≤j
  · exact Eventually.of_forall (fun p => by
      simp [component,high_vec high,TubeMetric.leaf,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega])
  have sym := ((S.surfaceReg.continuousAt.tendsto.comp (tends 2)).eventually S.symmetric)
  filter_upwards [S.tube_vec_leaf i,S.tube_vec_leaf j,S.induced,S.frame,sym] with p vi vj ind fr sy
  let q := proj 2 p
  have atLeaf : S.tube (proj 2 p)=S.X q := by
    have e := S.tube_sheet (proj 2 p)
    simp only [nested,show max 1 2=2 by decide] at e
    exact e.trans (S.cuts_leaf p)
  change S.ambient _ _ _=_
  rw [atLeaf,vi,vj]
  have b : q 2=p 2 := by simp [q,proj_apply]
  have casesI : i≤3 := by omega
  have casesJ : j≤3 := by omega
  change S.ambient (S.X q) (S.frameVec i q) (S.frameVec j q)=_
  have sym' (a c : V) : S.ambient (S.X q) a c=S.ambient (S.X q) c a := sy a c
  change Frame (S.ambient (S.X q)) (vec S.X 2 q) (vec S.X 3 q) (S.k q) (S.l q) at fr
  change S.ambient (S.X q) (vec S.X 2 q) (vec S.X 2 q)=_ ∧
    S.ambient (S.X q) (vec S.X 2 q) (vec S.X 3 q)=_ ∧
    S.ambient (S.X q) (vec S.X 3 q) (vec S.X 3 q)=_ at ind
  interval_cases i <;> interval_cases j <;> first | omega |
    simp [frameVec,velocity,TubeMetric.leaf,b,fr.kk,fr.ll,fr.kl,
      (sym' _ _).trans fr.uk,(sym' _ _).trans fr.wk,(sym' _ _).trans fr.ul,(sym' _ _).trans fr.wl,
      ind.1,ind.2.1,ind.2.2]

/-- The actual pullback of the ambient metric in the constructed tube. -/
def metric : TubeMetric.Metric where
  component := S.component
  regular := S.component_reg
  h := S.h
  b := S.b
  hreg := S.profileReg.of_le (by decide)
  breg := S.lapseReg.of_le (by decide)
  h0 := S.profileUnit
  b0 := S.lapseUnit
  central := S.central_components
  normal := S.normal_components

theorem chart_derivative_bijective : Function.Bijective (fderiv ℝ S.tube 0) := by
  let A := fderiv ℝ S.tube 0
  let g := S.ambient (S.tube 0)
  have sy : ∀ a b, g a b=g b a := by
    unfold g; rw [S.tube_center]; exact S.symmetric.self_of_nhds
  have upper (i j : Nat) (ij : i≤j) :
      g (A (axis i)) (A (axis j))=TubeMetric.leaf S.h S.b i j 0 := by
    change S.component i j 0=_
    simpa only [Function.comp_apply,map_zero,Pi.zero_apply] using (S.central_components i j ij).self_of_nhds
  have gram (i j : Nat) : g (A (axis i)) (A (axis j))=
      TubeMetric.leaf S.h S.b (min i j) (max i j) 0 := by
    by_cases ij : i≤j
    · simpa only [min_eq_left ij,max_eq_right ij] using upper i j ij
    · have ji := le_of_not_ge ij
      rw [sy,min_eq_right ji,max_eq_left ji]; exact upper j i ji
  have e (z : V) : z=z 0 • axis 0+z 1 • axis 1+z 2 • axis 2+z 3 • axis 3 := by
    funext i; fin_cases i <;> simp [axis,Fin.isValue]
  have separates (z : V) (zero : A z=0) : z=0 := by
    have eval (i : Nat) : g (A z) (A (axis i))=0 := by rw [zero]; simp
    have calcGram (i : Nat) : z 0*TubeMetric.leaf S.h S.b (min 0 i) (max 0 i) 0+
        z 1*TubeMetric.leaf S.h S.b (min 1 i) (max 1 i) 0+
        z 2*TubeMetric.leaf S.h S.b (min 2 i) (max 2 i) 0+
        z 3*TubeMetric.leaf S.h S.b (min 3 i) (max 3 i) 0=0 := by
      have eq := eval i
      rw [e z] at eq
      simpa only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,gram] using eq
    funext i; fin_cases i
    · simpa [TubeMetric.leaf,S.lapseUnit] using calcGram 1
    · simpa [TubeMetric.leaf,S.lapseUnit] using calcGram 0
    · simpa [TubeMetric.leaf,S.profileUnit] using calcGram 2
    · simpa [TubeMetric.leaf,S.profileUnit] using calcGram 3
  have inj : Function.Injective A := by
    intro a b eq
    exact sub_eq_zero.mp (separates (a-b) (by rw [map_sub,eq,sub_self]))
  exact ⟨inj, (LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mp inj⟩

/-- The constructed spacetime coordinates admit a local C³ inverse. -/
theorem local_chart : ∃ T : OpenPartialHomeomorph V V, (T : V → V)=S.tube ∧
    (0:V)∈T.source ∧ ContDiffAt ℝ 3 T.symm (S.tube 0) := by
  let A := fderiv ℝ S.tube 0
  let L := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr S.chart_derivative_bijective.1)
    (LinearMap.range_eq_top.mpr S.chart_derivative_bijective.2)
  have d : HasFDerivAt S.tube (L : V →L[ℝ] V) 0 := (S.tube_reg.differentiableAt (by decide)).hasFDerivAt
  exact ⟨S.tube_reg.toOpenPartialHomeomorph _ d (by decide),rfl,
    S.tube_reg.mem_toOpenPartialHomeomorph_source d (by decide),S.tube_reg.to_localInverse d (by decide)⟩

end Surface
end KerrNewmanAdSMOTS.EmbeddedTube
