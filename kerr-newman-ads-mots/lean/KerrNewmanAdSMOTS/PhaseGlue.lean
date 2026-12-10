module
public import KerrNewmanAdSMOTS.OrbitPhase

/-! Smooth angular coordinates over compact bands of regular heights. Modes
are aligned on one orbit before interpolation, so interpolation creates no
zeros. The finite interval cover involves no prior choice of a longitude. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits.Mode
open Filter Set Function Topology AxialSphere RotationAtlas SpherePotential Complex Real
open PoleTensors (Plane)
open scoped Topology ContDiff
variable {A : SmoothAction} {H : Sphere → ℝ}

theorem height_neighbourhood (h : Continuous H) {c : ℝ} {U : Set Sphere} (op : IsOpen U)
    (contains : ∀ x, H x=c → x∈U) : ∃ V, IsOpen V ∧ c∈V ∧ H ⁻¹' V ⊆ U := by
  let := compact_sphere
  refine ⟨(H '' Uᶜ)ᶜ,(h.isClosedMap _ op.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,eq⟩; exact hx (contains x eq)
  · intro x hx; by_contra no; exact hx ⟨x,no,rfl⟩

private theorem height_chart (h : A.Potential H) (m : A.SmoothMetric) (a : ℝ) (ha : a^2=1) :
    ContDiff ℝ ∞ (H ∘ embed a ha) := by
  rcases sq_eq_one_iff.mp ha with rfl|rfl
  · exact (A.potential_smooth h m).1
  · exact (A.potential_smooth h m).2

def valid (v : Mode A) (H : Sphere → ℝ) (a b : ℝ) := ∀ p, H p∈Icc a b → v.fn p≠0

/-- The transition can be confined to an arbitrarily small height interval. -/
theorem splice (h : A.Potential H) (m : A.SmoothMetric) (active : ∃ t x, A.act t x≠x)
    (f g : Mode A) {x : Sphere} (fx : f.fn x≠0) (gx : g.fn x≠0) {ε : ℝ} (eps : 0<ε) :
    ∃ (v : Mode A) (k : ℂ) (δ : ℝ), k≠0 ∧ 0<δ ∧ δ<ε ∧
      (∀ p, H p≤H x-δ → v.fn p=f.fn p) ∧
      (∀ p, H x+δ≤H p → v.fn p=k*g.fn p) ∧
      (∀ p, H p∈Ioo (H x-δ) (H x+δ) → v.fn p≠0) := by
  let k := f.fn x/g.fn x
  have kx : k*g.fn x=f.fn x := div_mul_cancel₀ _ gx
  let U := {p : Sphere | ‖k*g.fn p-f.fn p‖ < ‖f.fn p‖}
  have op : IsOpen U := isOpen_lt ((continuous_const.mul g.continuous).sub f.continuous).norm f.continuous.norm
  have fiber (y : Sphere) (eq : H y=H x) : y∈U := by
    obtain ⟨t,rfl⟩ := (A.native.orbit_iff_height active h x y).mpr eq.symm
    change ‖k*g.fn (A.act t x)-f.fn (A.act t x)‖ < ‖f.fn (A.act t x)‖
    rw [g.equivariant,f.equivariant,mul_left_comm k, kx,sub_self,norm_zero,norm_mul,phase_norm,one_mul]
    exact norm_pos_iff.mpr fx
  obtain ⟨V,ov,hv,subset⟩ := height_neighbourhood h.1 op fiber
  obtain ⟨d,pos,ball⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds hv)
  let δ := min d ε/2
  have δpos : 0<δ := half_pos (lt_min pos eps)
  have δd : δ<d := (half_lt_self (lt_min pos eps)).trans_le (min_le_left _ _)
  have δε : δ<ε := (half_lt_self (lt_min pos eps)).trans_le (min_le_right _ _)
  let χ (s : ℝ) := Real.smoothTransition ((s-(H x-δ))/(2*δ))
  have χs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let v : Mode A := {
    fn := fun p => f.fn p+(χ (H p):ℂ)*(k*g.fn p-f.fn p)
    smooth := fun a ha => (f.smooth a ha).add ((Complex.ofRealCLM.contDiff.comp
      (χs.comp (height_chart h m a ha))).mul ((contDiff_const.mul (g.smooth a ha)).sub (f.smooth a ha)))
    equivariant := fun t p => by rw [f.equivariant,g.equivariant,h.2.2.2]; ring }
  refine ⟨v,k,δ,div_ne_zero fx gx,δpos,δε,?_,?_,?_⟩
  · intro p hp
    have zero : χ (H p)=0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (by positivity))
    change f.fn p+(χ (H p):ℂ)*(k*g.fn p-f.fn p)=_; simp [zero]
  · intro p hp
    have one : χ (H p)=1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by positivity)).mpr (by linarith))
    change f.fn p+(χ (H p):ℂ)*(k*g.fn p-f.fn p)=_; simp [one]
  · intro p hp zero
    have mem : p∈U := subset (ball (by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; exact ⟨by linarith [hp.1],by linarith [hp.2]⟩))
    have bound : ‖(χ (H p):ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have eq : (χ (H p):ℂ)*(k*g.fn p-f.fn p)= -f.fn p := eq_neg_of_add_eq_zero_right zero
    exact (not_lt_of_ge (calc
      ‖f.fn p‖ = ‖(χ (H p):ℂ)*(k*g.fn p-f.fn p)‖ := by rw [eq,norm_neg]
      _ ≤ ‖k*g.fn p-f.fn p‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) bound)) mem

theorem band (h : A.Potential H) (m : A.SmoothMetric) (active : ∃ t x, A.act t x≠x)
    (eff : Effective A) {a b : ℝ} (ab : a≤b) (regular : Icc a b ⊆ H '' A.flow.moving) :
    ∃ v : Mode A, v.valid H a b := by
  classical
  have localMode (s : Icc a b) : ∃ (v : Mode A) (V : Set ℝ), IsOpen V ∧ s.val∈V ∧
      ∀ y, H y∈V → v.fn y≠0 := by
    obtain ⟨x,hx,ex⟩ := regular s.property
    obtain ⟨v,nz⟩ := exists_nonzero A eff hx
    have fiber (y : Sphere) (eq : H y=s.val) : v.fn y≠0 := by
      obtain ⟨t,rfl⟩ := (A.native.orbit_iff_height active h x y).mpr (ex.trans eq.symm)
      change v.fn (A.act t x)≠0; rw [v.equivariant]; exact mul_ne_zero (Complex.exp_ne_zero _) nz
    obtain ⟨V,o,pt,inc⟩ := height_neighbourhood h.1 (isOpen_ne_fun v.continuous (continuous_const (y:=0))) fiber
    exact ⟨v,V,o,pt,fun _ hp => inc hp⟩
  choose f V op pt good using localMode
  let W (s : Icc a b) : Set (Icc a b) := Subtype.val ⁻¹' V s
  obtain ⟨t,ta,mono,⟨N,last⟩,covers⟩ := exists_monotone_Icc_subset_open_cover_Icc ab
    (c:=W) (fun s => (op s).preimage continuous_subtype_val)
    (fun s _ => mem_iUnion.mpr ⟨s,pt s⟩)
  have pieces (n : ℕ) : ∃ v : Mode A, v.valid H (t n) (t (n+1)) := by
    obtain ⟨s,sub⟩ := covers n
    refine ⟨f s,fun y hy => good s y (sub (a:=⟨H y,(t n).property.1.trans hy.1,hy.2.trans (t (n+1)).property.2⟩) hy)⟩
  have join (n : ℕ) : ∃ v : Mode A, v.valid H a (t n) := by
    induction n with
    | zero =>
      obtain ⟨v,hv⟩ := pieces 0
      exact ⟨v,fun p hp => hv p ⟨ta.symm ▸ hp.1,hp.2.trans (mono (Nat.zero_le 1))⟩⟩
    | succ n ih =>
      obtain ⟨f,hf⟩ := ih
      obtain ⟨g,hg⟩ := pieces n
      obtain ⟨x,_,ex⟩ := regular (t n).property
      have fx := hf x ⟨ex.symm ▸ (t n).property.1,ex.le⟩
      have gx := hg x ⟨ex.ge,ex.le.trans (mono (Nat.le_succ n))⟩
      obtain ⟨v,k,δ,nz,pos,_,lo,hi,mid⟩ := splice h m active f g fx gx zero_lt_one
      refine ⟨v,fun p hp => ?_⟩
      by_cases l : H p≤H x-δ
      · rw [lo p l]; exact hf p ⟨hp.1,by linarith⟩
      by_cases r : H x+δ≤H p
      · rw [hi p r]; exact mul_ne_zero nz (hg p ⟨by linarith,hp.2⟩)
      exact mid p ⟨lt_of_not_ge l,lt_of_not_ge r⟩
  obtain ⟨v,hv⟩ := join N
  exact ⟨v,last N le_rfl ▸ hv⟩
end KerrNewmanAdSMOTS.SphereOrbits.Mode
