module
public import KerrNewmanAdSMOTS.PolarGauge
public import KerrNewmanAdSMOTS.PoleTensors
public import KerrNewmanAdSMOTS.IntervalExtension
/-! Recover the regular height coefficients E,H,C from the Cartesian metric
at each pole. The latitude tensor is specified only away from the poles;
in a stereographic disk it obeys the ordinary pullback law. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.StereographicMetric
open Set Real Filter PoleTensors
open scoped ContDiff Topology

abbrev closed := Icc (-1:ℝ) 1
abbrev interior := Ioo (-1:ℝ) 1

structure Disk where
  a : ℝ
  unit : a^2=1
  q : Plane → Tensor
  smooth : ContDiff ℝ ∞ q
  symmetric : ∀ p v w, q p v w=q p w v
  invariant : ∀ c s, c^2+s^2=1 → ∀ p v w, q (rotate c s p) (rotate c s v) (rotate c s w)=q p v w
  positive : ∀ p v, v≠0 → 0 < q p v v

def ht (a r : ℝ) := a*((1-r^2)/(1+r^2))
def radSq (a t : ℝ) := (1-a*t)/(1+a*t)
def patch (a : ℝ) := {t ∈ closed | 0 < 1+a*t}

theorem disk_id (D : Disk) {t : ℝ} (ht' : t ∈ patch D.a) :
    0 ≤ radSq D.a t ∧ ht D.a (sqrt (radSq D.a t))=t := by
  have bounds : -1 ≤ D.a*t ∧ D.a*t ≤ 1 := by
    rcases (sq_eq_one_iff.mp D.unit) with h|h <;> rw [h] <;> constructor <;> linarith [ht'.1.1,ht'.1.2]
  have nn : 0 ≤ radSq D.a t := div_nonneg (sub_nonneg.mpr bounds.2) ht'.2.le
  refine ⟨nn,?_⟩
  simp only [ht,sq_sqrt nn]
  have den : 1+radSq D.a t ≠ 0 := by linarith
  field_simp [den]; unfold radSq; field_simp [ht'.2.ne']; linear_combination 2*t*D.unit

/-- On the positive real ray of the disk use the vectors ∂z and ∂φ
to pull the latitude metric back to ∂r and the unit Cartesian azimuth.
The three equations have their denominators cleared. -/
structure Represents (D : Disk) (E H C : ℝ → ℝ) : Prop where
  radial : ∀ r : ℝ, 0 < r → 4*E (ht D.a r)=(1+r^2)^2*D.q (ray r) ex ex
  angular : ∀ r : ℝ, 0 < r → 4*H (ht D.a r)=(1+r^2)^2*D.q (ray r) ey ey
  mixed : ∀ r : ℝ, 0 < r → 16*r^2*C (ht D.a r) = -D.a*(1+r^2)^4*D.q (ray r) ex ey

structure PatchData (D : Disk) (E H C : ℝ → ℝ) where
  e : ℝ → ℝ
  h : ℝ → ℝ
  c : ℝ → ℝ
  de : ContDiffOn ℝ 2 e (patch D.a)
  dh : ContDiffOn ℝ 2 h (patch D.a)
  dc : ContDiffOn ℝ 2 c (patch D.a)
  glue : ∀ t ∈ interior, t ∈ patch D.a → e t=E t ∧ h t=H t ∧ c t=C t
  pole : e D.a=h D.a ∧ 0<h D.a

def coefficients (D : Disk) (E H C : ℝ → ℝ) (rep : Represents D E H C) : PatchData D E H C := by
  let data := Classical.choose (metric_coeff D.q D.smooth D.symmetric D.invariant)
  have spec := Classical.choose_spec (metric_coeff D.q D.smooth D.symmetric D.invariant)
  let gap := Classical.choose spec
  let cross := Classical.choose (Classical.choose_spec spec)
  obtain ⟨hd,hg,hc,eq⟩ := Classical.choose_spec (Classical.choose_spec spec)
  let u := radSq D.a
  let fac (t : ℝ) := (1+u t)^2/4
  have ratio : ContDiffOn ℝ 2 u (patch D.a) :=
    (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).div
      (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) (fun _ ht' => ht'.2.ne')
  have facd : ContDiffOn ℝ 2 fac (patch D.a) := ((contDiffOn_const.add ratio).pow 2).div_const _
  have map : MapsTo u (patch D.a) (Ici 0) := fun _ ht' => (disk_id D ht').1
  have Hreg : ContDiffOn ℝ 2 (data ∘ u) (patch D.a) := (hd.of_le (by simp)).comp ratio map
  have Greg : ContDiffOn ℝ 2 (gap ∘ u) (patch D.a) := (hg.of_le (by simp)).comp ratio map
  have Creg : ContDiffOn ℝ 2 (cross ∘ u) (patch D.a) := (hc.of_le (by simp)).comp ratio map
  refine {
    e := fun t => fac t*(data (u t)+u t*gap (u t))
    h := fun t => fac t*data (u t)
    c := fun t => -D.a*fac t^2*cross (u t)
    de := facd.mul (Hreg.add (ratio.mul Greg)), dh := facd.mul Hreg
    dc := (contDiffOn_const.mul (facd.pow 2)).mul Creg
    glue := ?_, pole := ?_ }
  · intro t hi ht'
    let r := sqrt (u t)
    have nn := (disk_id D ht').1
    have hpos : 0 < u t := by
      apply div_pos _ ht'.2
      rcases sq_eq_one_iff.mp D.unit with h|h <;> rw [h] <;> linarith [hi.1,hi.2]
    have rp : 0 < r := sqrt_pos.mpr hpos
    have rs : r^2 = u t := sq_sqrt nn
    have idt : ht D.a r=t := (disk_id D ht').2
    obtain ⟨eqe,eqc,eqh⟩ := eq r
    change D.q (ray r) ex ex=data (r^2)+r^2*gap (r^2) at eqe
    change D.q (ray r) ex ey=r^2*cross (r^2) at eqc
    change D.q (ray r) ey ey=data (r^2) at eqh
    have e := rep.radial r rp; have h := rep.angular r rp; have c := rep.mixed r rp
    rw [idt,eqe,rs] at e; rw [idt,eqh,rs] at h; rw [idt,eqc,rs] at c
    dsimp only [fac]
    refine ⟨by linarith only [e],by linarith only [h],?_⟩
    apply mul_left_cancel₀ hpos.ne'
    linear_combination -c/16
  · have u0 : u D.a=0 := by simp [u,radSq,← sq,D.unit]
    have val := (eq 0).2.2
    change _=data ((0:ℝ)^2) at val
    have pos := D.positive (ray 0) ey (by simp [ey])
    simp only [u0,fac,add_zero,one_pow,zero_mul,add_zero]
    simp only [zero_pow (by decide : 2≠0)] at val
    exact ⟨trivial,by linarith⟩

def join (f g : ℝ → ℝ) (z : ℝ) := if z=(-1:ℝ) then g z else f z

theorem assemble (a b : ℝ) (hn : a=1) (hs : b= -1) {f g orig : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (patch a))
    (hg : ContDiffOn ℝ 2 g (patch b)) (nf : ∀ t ∈ interior, t ∈ patch a → f t=orig t)
    (sg : ∀ t ∈ interior, t ∈ patch b → g t=orig t) :
    ContDiffOn ℝ 2 (join f g) closed ∧ EqOn (join f g) orig interior := by
  have top (t : ℝ) (ht : t ∈ closed) (lo : -1<t) : t ∈ patch a := ⟨ht,by rw [hn]; linarith⟩
  have bot (t : ℝ) (ht : t ∈ closed) (hi : t<1) : t ∈ patch b := ⟨ht,by rw [hs]; linarith⟩
  constructor
  · intro t ht
    by_cases l : t=(-1:ℝ)
    · subst t
      have nh : Iio (1:ℝ) ∈ 𝓝 (-1:ℝ) := Iio_mem_nhds (by norm_num)
      have mem : patch b ∈ 𝓝[closed] (-1:ℝ) := by
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds nh] with z hz hi using bot z hz hi
      apply (hg (-1) (bot _ ht (by norm_num))).mono_of_mem_nhdsWithin mem |>.congr_of_eventuallyEq_of_mem _ ht
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds nh] with z hz hi
      by_cases eq : z=(-1:ℝ)
      · simp [join,eq]
      · have lo : -1<z := lt_of_le_of_ne hz.1 (Ne.symm eq)
        simpa [join,eq] using (nf z ⟨lo,hi⟩ (top _ hz lo)).trans (sg z ⟨lo,hi⟩ (bot _ hz hi)).symm
    · have lt := lt_of_le_of_ne ht.1 (Ne.symm l)
      have nh : Ioi (-1:ℝ) ∈ 𝓝 t := Ioi_mem_nhds lt
      have mem : patch a ∈ 𝓝[closed] t := by
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds nh] with z hz lo using top z hz lo
      apply (hf t (top _ ht lt)).mono_of_mem_nhdsWithin mem |>.congr_of_eventuallyEq_of_mem _ ht
      filter_upwards [nhdsWithin_le_nhds nh] with z hz
      simp [join,ne_of_gt hz]
  · intro t ht
    simpa [join,ht.1.ne'] using nf t ht (top _ (Ioo_subset_Icc_self ht) ht.1)

/-- Construct latitude coefficients, with ordinary two-sided C² extensions,
from the two disks covering the sphere. Agreement on the open orbit interval
suffices; no values or derivative limits of E,H,C are imposed at the poles. -/
theorem global_metric (N S : Disk) (hn : N.a=1) (hs : S.a= -1)
    (E H C : ℝ → ℝ) (north : Represents N E H C) (south : Represents S E H C)
    (posH : ∀ z ∈ interior, 0<H z)
    (posDet : ∀ z ∈ interior, 0<E z*H z-(1-z^2)^2*(C z)^2) :
    ∃ R : PolarGauge.Raw, EqOn R.E E interior ∧ EqOn R.H H interior ∧ EqOn R.C C interior := by
  let n := coefficients N E H C north
  let s := coefficients S E H C south
  obtain ⟨de,ee⟩ := assemble N.a S.a hn hs n.de s.de (fun t i h => (n.glue t i h).1) (fun t i h => (s.glue t i h).1)
  obtain ⟨dh,eh⟩ := assemble N.a S.a hn hs n.dh s.dh (fun t i h => (n.glue t i h).2.1) (fun t i h => (s.glue t i h).2.1)
  obtain ⟨dc,ec⟩ := assemble N.a S.a hn hs n.dc s.dc (fun t i h => (n.glue t i h).2.2) (fun t i h => (s.glue t i h).2.2)
  obtain ⟨e,re,ae⟩ := IntervalExtension.extend (by norm_num : (-1:ℝ)<1) 2 _ de
  obtain ⟨h,rh,ah⟩ := IntervalExtension.extend (by norm_num : (-1:ℝ)<1) 2 _ dh
  obtain ⟨c,rc,ac⟩ := IntervalExtension.extend (by norm_num : (-1:ℝ)<1) 2 _ dc
  have ee' := (ae.mono Ioo_subset_Icc_self).trans ee
  have eh' := (ah.mono Ioo_subset_Icc_self).trans eh
  have ec' := (ac.mono Ioo_subset_Icc_self).trans ec
  have edges (z : ℝ) (hz : z=(-1:ℝ) ∨ z=1) : e z=h z ∧ 0<h z := by
    obtain rfl|rfl := hz
    · have hz : (-1:ℝ) ∈ closed := ⟨le_rfl,by norm_num⟩
      rw [ae hz,ah hz]; simp only [join,ite_true]; simpa only [hs] using s.pole
    · have hz : (1:ℝ) ∈ closed := ⟨by norm_num,le_rfl⟩
      have p := n.pole; rw [hn] at p
      rw [ae hz,ah hz]; norm_num [join] ; exact p
  refine ⟨⟨e,h,c,re,rh,rc,?_,?_,(edges _ (Or.inl rfl)).1,(edges _ (Or.inr rfl)).1⟩,ee',eh',ec'⟩
  · intro z hz
    by_cases l : z=(-1:ℝ); · exact (edges _ (Or.inl l)).2
    by_cases r : z=1; · exact (edges _ (Or.inr r)).2
    have i : z ∈ interior := ⟨lt_of_le_of_ne hz.1 (Ne.symm l),lt_of_le_of_ne hz.2 r⟩
    rw [eh' i]; exact posH z i
  · intro z hz
    by_cases l : z=(-1:ℝ)
    · subst z; obtain ⟨e1,p1⟩ := edges _ (Or.inl rfl); simpa [e1] using mul_pos p1 p1
    by_cases r : z=1
    · subst z; obtain ⟨e1,p1⟩ := edges _ (Or.inr rfl); simpa [e1] using mul_pos p1 p1
    have i : z ∈ interior := ⟨lt_of_le_of_ne hz.1 (Ne.symm l),lt_of_le_of_ne hz.2 r⟩
    rw [ee' i,eh' i,ec' i]; exact posDet z i

end KerrNewmanAdSMOTS.StereographicMetric
