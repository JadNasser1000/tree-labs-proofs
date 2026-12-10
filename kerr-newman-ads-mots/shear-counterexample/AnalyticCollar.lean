import AnalyticInput
import LocalTaylor

noncomputable section
namespace Treelabs.Cauchy
open CollarProgram Nagumo Metric Filter
open scoped Topology
set_option maxHeartbeats 2500000

def leaves : Expr → Finset Series
  | .known f => {f}
  | .var _ => ∅
  | .neg a | .dx _ a => leaves a
  | .add a b | .mul a b => by classical exact leaves a ∪ leaves b

def lookup (profiles : Series → Profile) (u : Slot → Field) (t : ℂ) : Expr → Field
  | .known a => fun z => profiles a (t,z)
  | .var i => u i
  | .neg a => -lookup profiles u t a
  | .add a b => lookup profiles u t a + lookup profiles u t b
  | .mul a b => lookup profiles u t a * lookup profiles u t b
  | .dx i a => D i (lookup profiles u t a)

private theorem from_leaves {P : Expr} {ext : Ext} {R K B : ℝ}
    (h : ∀ f ∈ leaves P, ∀ n, Hol R (ext f n) ∧ Bound R 0 (K*B^n) (ext f n)) :
    Raw ext R K B P := by
  classical
  induction P with
  | known f => exact h f (Finset.mem_singleton_self _)
  | var _ => trivial
  | neg _ ih | dx _ _ ih => exact ih h
  | add a b ia ib | mul a b ia ib =>
    exact ⟨ia (fun f hf => h _ (Finset.mem_union_left _ hf)),ib (fun f hf => h _ (Finset.mem_union_right _ hf))⟩

private theorem finite_cylinder (S : Finset Profile) (h : ∀ F ∈ S, AnalyticAt ℂ F 0) :
    ∃ r > 0, ∃ K ≥ 0, r ≤ 1 ∧ ∀ F ∈ S, ∀ s z, ‖s‖ ≤ r → ‖z‖ ≤ r →
      AnalyticAt ℂ F (s,z) ∧ ‖F (s,z)‖ ≤ K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,1,by norm_num,le_rfl,by simp⟩
  | @insert F S _ ih =>
    obtain ⟨r,hr,K,hk,h1,hS⟩ := ih fun G hg => h _ (Finset.mem_insert_of_mem hg)
    obtain ⟨r',hr',K',hk',hF⟩ := analytic_profile_cylinder F (h _ (Finset.mem_insert_self ..))
    refine ⟨min r r',lt_min hr hr',max K K',hk.trans (le_max_left ..),(min_le_left ..).trans h1,?_⟩
    intro G hg s z hs hz
    rcases Finset.mem_insert.mp hg with e|hg
    · subst G
      obtain ⟨ha,hb⟩ := hF s z (hs.trans (min_le_right ..)) (hz.trans (min_le_right ..))
      exact ⟨ha,hb.trans (le_max_right ..)⟩
    · obtain ⟨ha,hb⟩ := hS _ hg s z (hs.trans (min_le_left ..)) (hz.trans (min_le_left ..))
      exact ⟨ha,hb.trans (le_max_left ..)⟩

theorem profile_sum (F : Profile) (r : ℝ) (z : Point) (h :
    ∀ s, ‖s‖ < r → AnalyticAt ℂ F (s,z)) (t : ℂ) (ht : ‖t‖ < r) :
    total (profileCoeff F) t z = F (t,z) := by
  have hs : DifferentiableOn ℂ (fun s => F (s,z)) (ball (0:ℂ) r) := by
    intro s hm
    exact ((h s (by simpa using hm)).comp (f := fun w : ℂ => (w,z))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  have hzero := h 0 (by simpa using ((norm_nonneg t).trans_lt ht))
  have ht' : t ∈ ball (0:ℂ) r := by simpa using ht
  rw [← Complex.taylorSeries_eq_on_ball' ht' hs]
  apply tsum_congr
  intro n
  simp only [profileCoeff,normalD_fiber n F (0,z) hzero,sub_zero,div_eq_mul_inv]
  ring

private theorem lookup_eq (P : Expr) (F : Series → Profile) (u : Slot → Field)
    (t : ℂ) (R : ℝ) (h : ∀ f ∈ leaves P, Set.EqOn (total (profileCoeff (F f)) t)
      (fun z => F f (t,z)) (ball 0 R)) :
    Set.EqOn (value (fun f => profileCoeff (F f)) u t P) (lookup F u t P) (ball 0 R) := by
  classical
  induction P with
  | known f => exact h _ (Finset.mem_singleton_self _)
  | var i => exact fun _ _ => rfl
  | neg a ih => intro z hz; exact congrArg Neg.neg (ih h hz)
  | add a b ia ib | mul a b ia ib =>
    intro z hz
    have ha := ia (fun f hf => h f (Finset.mem_union_left _ hf)) hz
    have hb := ib (fun f hf => h f (Finset.mem_union_right _ hf)) hz
    first | exact congrArg₂ (·+·) ha hb | exact congrArg₂ (·*·) ha hb
  | dx i a ia =>
    intro z hz
    have he : value (fun f => profileCoeff (F f)) u t a =ᶠ[𝓝 z] lookup F u t a := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact ia h hy
    exact congrArg (fun (L : Point →L[ℂ] ℂ) => L (axis i)) he.fderiv_eq

/-- Common analytic chart bounds for all background profiles and all initial
components, obtained directly from their germs. -/
theorem input_cylinder (d : Background) (F : Series → Profile) (ini : Slot → Field)
    (hi : ∀ i, AnalyticAt ℂ (ini i) 0)
    (hF : ∀ i f, f ∈ leaves (rhs d i) → AnalyticAt ℂ (F f) 0) :
    ∃ R > 0, ∃ K ≥ 0, R ≤ 1 ∧
      (∀ i, Hol R (ini i) ∧ Bound R 0 K (ini i)) ∧
      (∀ i, Raw (fun f => profileCoeff (F f)) R K (1/R) (rhs d i)) ∧
      ∀ i f, f ∈ leaves (rhs d i) → ∀ s z, ‖s‖ ≤ R → ‖z‖ ≤ R → AnalyticAt ℂ (F f) (s,z) := by
  classical
  let fixed := Finset.univ.biUnion (fun i => leaves (rhs d i))
  let I (i : Slot) : Profile := fun p => ini i p.2
  let S := fixed.image F ∪ Finset.univ.image I
  have iniMem i : I i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have fMem i f (hf : f ∈ leaves (rhs d i)) : F f ∈ S := Finset.mem_union_left _ <|
    Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hf⟩)
  have han : ∀ p ∈ S, AnalyticAt ℂ p 0 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,_,hi'⟩ := Finset.mem_biUnion.mp hf
      exact hF i _ hi'
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (hi i).comp (f := fun p : Cylinder => p.2) analyticAt_snd
  obtain ⟨R,hR,K,hK,h1,hC⟩ := finite_cylinder S han
  let ext := fun f => profileCoeff (F f)
  have hρ : ‖(0:ℂ)‖ ≤ R := by simpa using hR.le
  have hInit (i) : Hol R (ini i) ∧ Bound R 0 K (ini i) := by
    constructor
    · intro z hz
      have h := (hC _ (iniMem i) 0 z hρ (by simpa using (Metric.mem_ball.mp hz).le)).1
      exact h.comp (f := fun w : Point => ((0:ℂ),w)) (analyticAt_const.prod analyticAt_id)
    · intro z hz
      simpa [I] using (hC _ (iniMem i) 0 z hρ hz.le).2
  have hRaw (i) : Raw ext R K (1/R) (rhs d i) := by
    apply from_leaves
    intro f hf
    exact analytic_profile_bounds _ R R K hR fun s z hs hz => hC _ (fMem i f hf) s z hs hz.le
  exact ⟨R,hR,K,hK,h1,hInit,hRaw,fun i f hf s z hs hz => (hC _ (fMem i f hf) s z hs hz).1⟩

/-- The solved collar system, expressed directly in the supplied holomorphic
background profiles. Only analyticity of the input germs appears in the
hypotheses; positive radii, derivative exchanges and the solution are conclusions. -/
theorem analytic_collar_germ (d : Background) (F : Series → Profile) (ini : Slot → Field)
    (hi : ∀ i, AnalyticAt ℂ (ini i) 0)
    (hF : ∀ i f, f ∈ leaves (rhs d i) → AnalyticAt ℂ (F f) 0) :
    ∃ r > 0, ∃ ε > 0, ∃ u : ℂ → Slot → Field,
      (u = fun t i => total (fun n => series (fun f => profileCoeff (F f)) (rhs d) ini n i) t) ∧
      (∀ i z, ‖z‖ < r → u 0 i z = ini i z) ∧
      ∀ t, ‖t‖ < ε → ∀ i z, ‖z‖ < r →
        HasDerivAt (fun w => u w i z) (lookup F (u t) t (rhs d i) z) t := by
  obtain ⟨R,hR,K,hK,h1,hInit,hRaw,hC⟩ := input_cylinder d F ini hi hF
  let ext := fun f => profileCoeff (F f)
  obtain ⟨ε,hε,u,hdef,hu0,hu⟩ := local_collar_solution d ext ini R K (1/R)
    hR h1 hK (by positivity) hInit hRaw
  refine ⟨R/2,by positivity,min ε R,lt_min hε hR,u,hdef,hu0,?_⟩
  intro t ht i z hz
  apply (hu t (ht.trans_le (min_le_left ..)) i z hz).congr_deriv
  apply lookup_eq _ _ _ _ (R/2) _ (by simpa using hz)
  intro f hf y hy
  have hyr : ‖y‖ < R/2 := by simpa using hy
  exact profile_sum (F f) R y (fun s hs => hC i f hf s y hs.le (by linarith))
    t (ht.trans_le (min_le_right ..))
end Treelabs.Cauchy
