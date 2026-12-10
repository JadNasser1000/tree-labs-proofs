module
public import KerrNewmanAdSMOTS.TubeDifferential

/-! Smooth continuation of a null normal from a spacelike surface to its
nearby deformations, in an arbitrary ambient spacetime chart. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.TubeNormal
open TubeDifferential Filter Real
open scoped Topology ContDiff
abbrev Form := V →L[ℝ] V →L[ℝ] ℝ

def det (g : Form) (u w : V) := g u u*g w w-(g u w)^2

def perp (g : Form) (u w v : V) :=
  v - ((g w w*g u v-g u w*g w v)/det g u w) • u -
      ((g u u*g w v-g u w*g u v)/det g u w) • w

theorem perp_orthogonal (g : Form) (u w v : V) (symm : g u w=g w u)
    (nz : det g u w≠0) : g u (perp g u w v)=0 ∧ g w (perp g u w v)=0 := by
  simp only [perp,map_sub,map_smul,smul_eq_mul,← symm]
  constructor <;> field_simp [nz] <;> unfold det <;> ring

theorem perp_fixed (g : Form) (u w v : V) (h : g u v=0) (h' : g w v=0) :
    perp g u w v=v := by simp [perp,h,h']

def disc (g : Form) (p q : V) := (g p q)^2-g p p*g q q
def addNull (g : Form) (p q : V) := p +
  (g p p/(-g p q+sqrt (disc g p q))) • q

theorem addNull_null (g : Form) (p q : V) (hs : g p q=g q p)
    (hpq : g p q<0) (hd : 0≤disc g p q) : g (addNull g p q) (addNull g p q)=0 := by
  have den : 0< -g p q + sqrt (disc g p q) := by linarith [sqrt_nonneg (disc g p q)]
  have sq := sq_sqrt hd
  unfold disc at sq
  simp only [addNull,map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,← hs]
  field_simp [den.ne']
  unfold disc
  linear_combination (g p p)*sq

def outgoing (g : Form) (u w k l : V) :=
  addNull g (perp g u w k) (perp g u w l)

theorem outgoing_fixed (g : Form) (u w k l : V) (hu : g u k=0) (hw : g w k=0)
    (hn : g k k=0) : outgoing g u w k l=k := by
  simp [outgoing,perp_fixed g u w k hu hw,addNull,hn]

theorem outgoing_orthogonal (g : Form) (u w k l : V) (hs : g u w=g w u)
    (nz : det g u w≠0) : g u (outgoing g u w k l)=0 ∧ g w (outgoing g u w k l)=0 := by
  have a := perp_orthogonal g u w k hs nz
  have b := perp_orthogonal g u w l hs nz
  simp [outgoing,addNull,a.1,a.2,b.1,b.2]

section
variable {g : V → Form} {u w k l : V → V} {n : ℕ∞ω} {z : V}
private theorem det_reg (hg : ContDiffAt ℝ n g z) (hu : ContDiffAt ℝ n u z)
    (hw : ContDiffAt ℝ n w z) : ContDiffAt ℝ n (fun t => det (g t) (u t) (w t)) z := by
  unfold det; fun_prop
private theorem perp_reg (hg : ContDiffAt ℝ n g z) (hu : ContDiffAt ℝ n u z)
    (hw : ContDiffAt ℝ n w z) (hk : ContDiffAt ℝ n k z) (nz : det (g z) (u z) (w z)≠0) :
    ContDiffAt ℝ n (fun t => perp (g t) (u t) (w t) (k t)) z := by
  have hd := det_reg hg hu hw
  unfold perp
  exact (hk.sub (((((hg.clm_apply hw).clm_apply hw).mul ((hg.clm_apply hu).clm_apply hk)).sub
    (((hg.clm_apply hu).clm_apply hw).mul ((hg.clm_apply hw).clm_apply hk))).div hd nz |>.smul hu)).sub
    (((((hg.clm_apply hu).clm_apply hu).mul ((hg.clm_apply hw).clm_apply hk)).sub
    (((hg.clm_apply hu).clm_apply hw).mul ((hg.clm_apply hu).clm_apply hk))).div hd nz |>.smul hw)

structure Frame (g : Form) (u w k l : V) : Prop where
  nondegenerate : det g u w≠0
  uk : g u k=0
  wk : g w k=0
  ul : g u l=0
  wl : g w l=0
  kk : g k k=0
  kl : g k l= -1
  ll : g l l=0

/-- Smoothness and the null and orthogonality equations hold on an open
neighborhood. Only the initial two tangent vectors and null pair are normalized. -/
theorem continuation (hg : ContDiffAt ℝ n g z) (hu : ContDiffAt ℝ n u z)
    (hw : ContDiffAt ℝ n w z) (hk : ContDiffAt ℝ n k z) (hl : ContDiffAt ℝ n l z)
    (hs : ∀ᶠ t in 𝓝 z, ∀ a b, g t a b=g t b a) (hf : Frame (g z) (u z) (w z) (k z) (l z)) :
    let N := fun t => outgoing (g t) (u t) (w t) (k t) (l t)
    ContDiffAt ℝ n N z ∧ N z=k z ∧
      ∀ᶠ t in 𝓝 z, g t (N t) (N t)=0 ∧ g t (u t) (N t)=0 ∧ g t (w t) (N t)=0 := by
  let P := fun t => perp (g t) (u t) (w t) (k t)
  let Q := fun t => perp (g t) (u t) (w t) (l t)
  have hp : ContDiffAt ℝ n P z := perp_reg hg hu hw hk hf.nondegenerate
  have hq : ContDiffAt ℝ n Q z := perp_reg hg hu hw hl hf.nondegenerate
  have p0 : P z=k z := perp_fixed _ _ _ _ hf.uk hf.wk
  have q0 : Q z=l z := perp_fixed _ _ _ _ hf.ul hf.wl
  have pq := (hg.clm_apply hp).clm_apply hq
  have pp := (hg.clm_apply hp).clm_apply hp
  have qq := (hg.clm_apply hq).clm_apply hq
  have hd : ContDiffAt ℝ n (fun t => disc (g t) (P t) (Q t)) z := (pq.pow 2).sub (pp.mul qq)
  have hd0 : disc (g z) (P z) (Q z)=1 := by simp [disc,p0,q0,hf.kl,hf.kk]
  have hpq0 : g z (P z) (Q z)<0 := by simp [p0,q0,hf.kl]
  have root := hd.sqrt (hd0.trans_ne one_ne_zero)
  have den : -g z (P z) (Q z)+sqrt (disc (g z) (P z) (Q z))≠0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (neg_pos.mpr hpq0) (sqrt_nonneg _))
  refine ⟨hp.add ((pp.div (pq.neg.add root) den).smul hq),outgoing_fixed _ _ _ _ _ hf.uk hf.wk hf.kk,?_⟩
  filter_upwards [hs,(det_reg hg hu hw).continuousAt.eventually_ne hf.nondegenerate,
    pq.continuousAt.eventually_lt continuousAt_const hpq0,
    continuousAt_const.eventually_lt hd.continuousAt (show 0<disc (g z) (P z) (Q z) by rw [hd0]; norm_num)]
    with t sym nz neg pos
  exact ⟨addNull_null _ (P t) (Q t) (sym _ _) neg pos.le,outgoing_orthogonal _ _ _ _ _ (sym _ _) nz⟩
end
end KerrNewmanAdSMOTS.TubeNormal
