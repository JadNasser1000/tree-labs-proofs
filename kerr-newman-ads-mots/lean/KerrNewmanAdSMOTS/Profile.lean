module
public import KerrNewmanAdSMOTS.Meridian
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.Order.ProjIcc
/-! The angular metric coefficient, including its two pole boundary slopes,
constructed from the arclength profile of a regular meridian. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.Meridian
open Set Filter MeasureTheory
open scoped Topology

structure RegularMeridian where
  length : ℝ
  r2 : ℝ
  ρ : ℝ → ℝ
  slope : ℝ → ℝ
  length_pos : 0 < length
  radius_pos : 0 < r2
  pos : ∀ s ∈ Ioo (0:ℝ) length, 0 < ρ s
  area : ∫ s in (0:ℝ)..length, ρ s = 2*r2
  deriv : ∀ s, HasDerivAt ρ (slope s) s
  continuousSlope : Continuous slope
  south : ρ 0 = 0
  north : ρ length = 0
  southSlope : slope 0 = 1
  northSlope : slope length = -1

namespace RegularMeridian
variable (D : RegularMeridian)
theorem cont : Continuous D.ρ := continuous_iff_continuousAt.mpr fun s => (D.deriv s).continuousAt

theorem range_coord : StrictMonoOn (coord D.ρ D.r2) (Icc (0:ℝ) D.length) ∧
    coord D.ρ D.r2 '' Icc 0 D.length = Icc (-1) 1 :=
  coord_bijective_on _ D.cont D.radius_pos D.length_pos.le D.pos D.area

def chart : Icc (0:ℝ) D.length ≃ₜ Icc (-1:ℝ) 1 := by
  let f (s : Icc (0:ℝ) D.length) : Icc (-1:ℝ) 1 :=
    ⟨coord D.ρ D.r2 s, D.range_coord.2 ▸ mem_image_of_mem _ s.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext (D.range_coord.1.injOn x.property y.property (congrArg Subtype.val eq))
    · intro x
      obtain ⟨s,hs,h⟩ : x.val ∈ coord D.ρ D.r2 '' Icc 0 D.length := D.range_coord.2.symm ▸ x.property
      exact ⟨⟨s,hs⟩,Subtype.ext h⟩
  let e := Equiv.ofBijective f bij
  have hc : Continuous (coord D.ρ D.r2) := continuous_iff_continuousAt.mpr
    fun s => (coord_derivative _ D.cont _ s).continuousAt
  exact (show Continuous e from (hc.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2

theorem chart_val (s : Icc (0:ℝ) D.length) : (D.chart s : ℝ) = coord D.ρ D.r2 s := rfl

def arc (x : ℝ) : ℝ := (D.chart.symm (projIcc (-1:ℝ) 1 (by norm_num) x) : ℝ)
theorem arc_cont : Continuous D.arc :=
  continuous_subtype_val.comp (D.chart.symm.continuous.comp continuous_projIcc)

theorem coord_arc {x : ℝ} (h : x ∈ Icc (-1:ℝ) 1) : coord D.ρ D.r2 (D.arc x) = x := by
  unfold arc; rw [← D.chart_val, D.chart.apply_symm_apply,projIcc_of_mem _ h]

theorem arc_coord {s : ℝ} (hs : s ∈ Icc (0:ℝ) D.length) : D.arc (coord D.ρ D.r2 s) = s := by
  let t : Icc (0:ℝ) D.length := ⟨s,hs⟩
  change (D.chart.symm (projIcc _ _ _ (D.chart t).val)).val = s
  rw [projIcc_of_mem _ (D.chart t).property,D.chart.symm_apply_apply]

theorem end_coords : coord D.ρ D.r2 0 = -1 ∧ coord D.ρ D.r2 D.length = 1 := by
  have hr := D.radius_pos.ne'
  constructor
  · simp [coord]
  · rw [coord,D.area]; field_simp; ring

theorem arc_ends : D.arc (-1) = 0 ∧ D.arc 1 = D.length := by
  rw [← D.end_coords.1,← D.end_coords.2]
  exact ⟨D.arc_coord ⟨le_rfl,D.length_pos.le⟩,D.arc_coord ⟨D.length_pos.le,le_rfl⟩⟩

theorem arc_inside {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : D.arc x ∈ Ioo (0:ℝ) D.length := by
  have mem : D.arc x ∈ Icc (0:ℝ) D.length := (D.chart.symm _).property
  have hh := D.coord_arc (Ioo_subset_Icc_self hx)
  constructor
  · refine lt_of_le_of_ne mem.1 ?_; intro eq
    rw [← eq,D.end_coords.1] at hh; exact hx.1.ne hh
  · refine lt_of_le_of_ne mem.2 ?_; intro eq
    rw [eq,D.end_coords.2] at hh; exact hx.2.ne hh.symm

theorem arc_derivative {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt D.arc (D.ρ (D.arc x)/D.r2)⁻¹ x := by
  apply HasDerivAt.of_local_left_inverse D.arc_cont.continuousAt (coord_derivative _ D.cont ..)
    (div_ne_zero (D.pos _ (D.arc_inside hx)).ne' D.radius_pos.ne')
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using D.coord_arc (Ioo_subset_Icc_self hy)

def profile (x : ℝ) := D.ρ (D.arc x)^2/D.r2

theorem profile_interior {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    0 < D.profile x ∧ HasDerivAt D.profile (2*D.slope (D.arc x)) x := by
  have hp := D.pos _ (D.arc_inside hx)
  have hr := D.radius_pos
  refine ⟨div_pos (sq_pos_of_pos hp) hr,?_⟩
  have h := ((((D.deriv _).comp x (D.arc_derivative hx)).pow 2).div_const D.r2)
  convert h using 1
  · rfl
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_apply]
    field_simp

theorem pole_data : D.profile (-1) = 0 ∧ D.profile 1 = 0 ∧
    HasDerivWithinAt D.profile 2 (Ici (-1:ℝ)) (-1) ∧
    HasDerivWithinAt D.profile (-2) (Iic (1:ℝ)) 1 := by
  have cf : Continuous D.profile := ((D.cont.comp D.arc_cont).pow 2).div_const _
  have cs : Continuous (fun x => 2*D.slope (D.arc x)) :=
    continuous_const.mul (D.continuousSlope.comp D.arc_cont)
  have diff : DifferentiableOn ℝ D.profile (Ioo (-1:ℝ) 1) :=
    fun _ hx => (D.profile_interior hx).2.differentiableAt.differentiableWithinAt
  have l : Ioo (-1:ℝ) 1 ∈ 𝓝[>] (-1:ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have r : Ioo (-1:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by norm_num)
  refine ⟨by simp [profile,D.arc_ends.1,D.south],by simp [profile,D.arc_ends.2,D.north],?_,?_⟩
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv diff cf.continuousAt.continuousWithinAt l
    have ht := (cs.continuousAt (x:=(-1:ℝ))).continuousWithinAt (s:=Ioi (-1:ℝ))
    have eq : _root_.deriv D.profile =ᶠ[𝓝[>] (-1:ℝ)] (fun x => 2*D.slope (D.arc x)) := by
      filter_upwards [l] with x hx using (D.profile_interior hx).2.deriv
    apply Filter.Tendsto.congr' eq.symm
    simpa [ContinuousWithinAt,D.arc_ends.1,D.southSlope] using ht
  · apply hasDerivWithinAt_Iic_of_tendsto_deriv diff cf.continuousAt.continuousWithinAt r
    have ht := (cs.continuousAt (x:=(1:ℝ))).continuousWithinAt (s:=Iio (1:ℝ))
    have eq : _root_.deriv D.profile =ᶠ[𝓝[<] (1:ℝ)] (fun x => 2*D.slope (D.arc x)) := by
      filter_upwards [r] with x hx using (D.profile_interior hx).2.deriv
    apply Filter.Tendsto.congr' eq.symm
    simpa [ContinuousWithinAt,D.arc_ends.2,D.northSlope] using ht

end RegularMeridian
end KerrNewmanAdSMOTS.Meridian
