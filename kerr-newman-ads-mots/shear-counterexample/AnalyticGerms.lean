import MixedDirections
import Mathlib.Order.Filter.Germ.Basic

noncomputable section
namespace Treelabs.AnalyticGerms
open Filter Treelabs.Directions
open scoped Topology
abbrev Raw := Germ (𝓝 (0:Event)) ℂ
def analytic (g : Raw) : Prop := g.liftOn (fun f => AnalyticAt ℂ f 0)
  (fun _ _ e => propext ⟨fun h => h.congr e,fun h => h.congr e.symm⟩)

def ringOfGerms : Subring Raw where
  carrier := {g | analytic g}
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const
  add_mem' := by
    intro a b
    induction a using Germ.inductionOn with | _ f =>
    induction b using Germ.inductionOn with | _ g =>
    exact fun (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) => hf.add hg
  mul_mem' := by
    intro a b
    induction a using Germ.inductionOn with | _ f =>
    induction b using Germ.inductionOn with | _ g =>
    exact fun (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) => hf.mul hg
  neg_mem' := by
    intro a
    induction a using Germ.inductionOn with | _ f =>
    exact fun (hf : AnalyticAt ℂ f 0) => hf.neg
abbrev A := ↥ringOfGerms
def ofFun (f : Scalar) (h : AnalyticAt ℂ f 0) : A := ⟨Germ.ofFun f,h⟩
theorem eq_iff (f g : Scalar) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ofFun f hf = ofFun g hg ↔ f =ᶠ[𝓝 0] g := Subtype.ext_iff.trans Germ.coe_eq

private def diffRaw (v : Event) : Raw → Raw := Germ.map' (diff v) (fun _ _ => congr_diff v)
def d (v : Event) (a : A) : A := ⟨diffRaw v a.1,by
  obtain ⟨a,ha⟩ := a
  induction a using Germ.inductionOn with | _ f =>
  exact analytic_diff v (show AnalyticAt ℂ f 0 from ha)⟩
private theorem repres (a : A) : ∃ (f : Scalar) (h : AnalyticAt ℂ f 0), ofFun f h = a := by
  obtain ⟨a,ha⟩ := a
  induction a using Germ.inductionOn with | _ f => exact ⟨f,ha,rfl⟩
theorem d_ofFun (v : Event) (f : Scalar) (hf : AnalyticAt ℂ f 0) :
    d v (ofFun f hf) = ofFun (diff v f) (analytic_diff v hf) := rfl
theorem d_add (v : Event) (a b : A) : d v (a+b) = d v a + d v b := by
  obtain ⟨f,hf,rfl⟩ := repres a; obtain ⟨g,hg,rfl⟩ := repres b
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with p h k
  exact congrArg (fun L : Event →L[ℂ] ℂ => L v)
    (h.differentiableAt.hasFDerivAt.add k.differentiableAt.hasFDerivAt).fderiv
theorem d_mul (v : Event) (a b : A) : d v (a*b) = d v a*b+a*d v b := by
  obtain ⟨f,hf,rfl⟩ := repres a; obtain ⟨g,hg,rfl⟩ := repres b
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with p h k
  have he := congrArg (fun L : Event →L[ℂ] ℂ => L v)
    (h.differentiableAt.hasFDerivAt.mul k.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (f*g) p v = _
  rw [he]; change f p * fderiv ℂ g p v + g p * fderiv ℂ f p v = fderiv ℂ f p v * g p + f p * fderiv ℂ g p v
  ring
theorem d_zero (v : Event) : d v 0 = 0 := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun p => by change fderiv ℂ (fun _ : Event => (0:ℂ)) p _ = 0; simp
theorem d_neg (v : Event) (a : A) : d v (-a) = -d v a := by
  apply eq_neg_of_add_eq_zero_left; rw [← d_add,neg_add_cancel,d_zero]
theorem d_sub (v : Event) (a b : A) : d v (a-b) = d v a-d v b := by
  simp only [sub_eq_add_neg,d_add,d_neg]
theorem commute (v w : Event) (a : A) : d v (d w a) = d w (d v a) := by
  obtain ⟨f,hf,rfl⟩ := repres a
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt] with p h; exact mixed v w h
def scalar (c : ℂ) := ofFun (fun _ => c) analyticAt_const
theorem d_scalar (v : Event) (c : ℂ) : d v (scalar c) = 0 := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun p => by change fderiv ℂ (fun _ : Event => c) p _ = 0; simp
end Treelabs.AnalyticGerms
