module
public import KerrNewmanAdSMOTS.StereographicMetric
/-! Regularity of both latitude coefficients of the normal rotation one-form.
In (t,φ), the smooth invariant one-form is A dt + (1-t²) B dφ. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.StereographicForm
open Set Real PoleTensors StereographicMetric
open scoped ContDiff

structure DiskForm (D : Disk) (A B : ℝ → ℝ) where
  form : Plane → Form
  smooth : ContDiff ℝ ∞ form
  invariant : ∀ c s, c^2+s^2=1 → ∀ p v, form (rotate c s p) (rotate c s v)=form p v
  radial : ∀ r : ℝ, 0 < r → 4*r*A (ht D.a r) = -D.a*(1+r^2)^2*form (ray r) ex
  angular : ∀ r : ℝ, 0 < r → 4*r^2*B (ht D.a r) = (1+r^2)^2*form (ray r) (r • ey)

theorem local_coeff {D : Disk} {A B : ℝ → ℝ} (F : DiskForm D A B) :
    ∃ u v : ℝ → ℝ, ContDiffOn ℝ 2 u (patch D.a) ∧ ContDiffOn ℝ 2 v (patch D.a) ∧
      ∀ t ∈ interior, t ∈ patch D.a → u t=A t ∧ v t=B t := by
  obtain ⟨U,V,hU,hV,eq⟩ := form_coeff F.form F.smooth F.invariant
  let b := radSq D.a
  let fac (t : ℝ) := (1+b t)^2/4
  have ratio : ContDiffOn ℝ 2 b (patch D.a) :=
    (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).div
      (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) (fun _ ht' => ht'.2.ne')
  have facd : ContDiffOn ℝ 2 fac (patch D.a) := ((contDiffOn_const.add ratio).pow 2).div_const _
  have mp : MapsTo b (patch D.a) (Ici 0) := fun _ hz => (disk_id D hz).1
  refine ⟨fun t => -D.a*fac t*U (b t),fun t => fac t*V (b t),
    (contDiffOn_const.mul facd).mul ((hU.of_le (by simp)).comp ratio mp),
    facd.mul ((hV.of_le (by simp)).comp ratio mp),?_⟩
  intro t hi ht'
  let r := sqrt (b t)
  have bp : 0<b t := by
    apply div_pos _ ht'.2
    rcases sq_eq_one_iff.mp D.unit with h|h <;> rw [h] <;> linarith [hi.1,hi.2]
  have rp : 0<r := sqrt_pos.mpr bp
  have rs : r^2=b t := sq_sqrt bp.le
  have idt : ht D.a r=t := (disk_id D ht').2
  have e := F.radial r rp
  have h := F.angular r rp
  rw [idt,(eq r).1,rs] at e
  rw [idt,(eq r).2,rs] at h
  dsimp [fac]
  constructor
  · apply mul_left_cancel₀ rp.ne'; linear_combination -e/4
  · apply mul_left_cancel₀ bp.ne'; linear_combination -h/4

theorem global_coeff (N S : Disk) (hn : N.a=1) (hs : S.a= -1)
    {A B : ℝ → ℝ} (north : DiskForm N A B) (south : DiskForm S A B) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ EqOn u A interior ∧ EqOn v B interior := by
  obtain ⟨a,b,da,db,na⟩ := local_coeff north
  obtain ⟨c,d,dc,dd,sa⟩ := local_coeff south
  obtain ⟨smA,eqA⟩ := assemble _ _ hn hs da dc (fun z i p => (na z i p).1) (fun z i p => (sa z i p).1)
  obtain ⟨smB,eqB⟩ := assemble _ _ hn hs db dd (fun z i p => (na z i p).2) (fun z i p => (sa z i p).2)
  obtain ⟨u,du,eu⟩ := IntervalExtension.extend (by norm_num : (-1:ℝ)<1) 2 _ smA
  obtain ⟨v,dv,ev⟩ := IntervalExtension.extend (by norm_num : (-1:ℝ)<1) 2 _ smB
  exact ⟨u,v,du,dv,(eu.mono Ioo_subset_Icc_self).trans eqA,(ev.mono Ioo_subset_Icc_self).trans eqB⟩

end KerrNewmanAdSMOTS.StereographicForm
