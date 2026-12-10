import SeedReality

noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Cauchy Treelabs.CollarProgram Treelabs.Nagumo
set_option maxHeartbeats 1800000

def movePoint (c : Point) (f : Field) (z : Point) := f (c+z)
def moveProfile (c : Point) (f : Profile) (p : Cylinder) := f (((0:ℂ),c)+p)
def moveExpr (c : Point) : Expr → Expr
  | .known f => .known (moveProfile c f)
  | .var i => .var i
  | .neg p => -moveExpr c p
  | .add p q => moveExpr c p + moveExpr c q
  | .mul p q => moveExpr c p * moveExpr c q
  | .dx a p => .dx a (moveExpr c p)
def moveBackground (c : Point) (d : Background) : Background where
  metric i j := moveProfile c (d.metric i j)
  inv i j := moveProfile c (d.inv i j)
  conn k i j := moveProfile c (d.conn k i j)
  scalar := moveProfile c d.scalar
  velocity i j := moveProfile c (d.velocity i j)
  tangential i j := moveProfile c (d.tangential i j)
  cosmological := d.cosmological

private theorem shift_rhs (c : Point) (d : Background) (i : Slot) :
    rhs (moveBackground c d) i = moveExpr c (rhs d i) := by cases i <;> rfl

private theorem shift_normal (c : Point) (F : Profile) (n : Nat) :
    normalD n (moveProfile c F) = moveProfile c (normalD n F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext p
    change (fderiv ℂ (normalD n (moveProfile c F)) p) _ = _
    rw [ih]
    exact congrArg (fun (L : Cylinder →L[ℂ] ℂ) => L (1,0))
      (fderiv_comp_add_left (𝕜 := ℂ) (f := normalD n F) (x := p) ((0:ℂ),c))

private theorem shift_coeff (c : Point) (F : Profile) (n : Nat) :
    profileCoeff (moveProfile c F) n = movePoint c (profileCoeff F n) := by
  funext z
  simp only [profileCoeff,shift_normal,moveProfile,movePoint,show ((0:ℂ),c)+((0:ℂ),z) = (0,c+z) from Prod.ext (zero_add _) rfl]

private theorem shift_eval (c : Point) (V W : Coefficients) (p : Expr) (n : Nat)
    (h : ∀ k ≤ n, ∀ i, W k i = movePoint c (V k i)) :
    eval profileCoeff W (moveExpr c p) n = movePoint c (eval profileCoeff V p n) := by
  induction p generalizing n with
  | known f => exact shift_coeff c f n
  | var i => exact h n le_rfl i
  | neg p ih => exact congrArg Neg.neg (ih n h)
  | add p q ip iq => exact congrArg₂ (·+·) (ip n h) (iq n h)
  | dx a p ih =>
    funext z
    change fderiv ℂ (eval profileCoeff W (moveExpr c p) n) z _ = _
    rw [ih n h]
    exact congrArg (fun (L : Point →L[ℂ] ℂ) => L (axis a))
      (fderiv_comp_add_left (𝕜 := ℂ) (f := eval profileCoeff V p n) (x := z) c)
  | mul p q ip iq =>
    funext z
    change (∑ k ∈ Finset.range (n+1), _*_) = ∑ k ∈ Finset.range (n+1), _*_
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [ip k (fun j hj => h j (hj.trans hk')),iq (n-k) (fun j hj => h j (hj.trans (Nat.sub_le ..)))]
    rfl

theorem canonical_translate (c : Point) (d : Background) (ini : Slot → Field) (t : ℂ)
    (i : Slot) (z : Point) :
    canonical (moveBackground c d) (fun j => movePoint c (ini j)) t i z =
      canonical d ini t i (c+z) := by
  let V := series profileCoeff (rhs d) ini
  let W := series profileCoeff (rhs (moveBackground c d)) (fun j => movePoint c (ini j))
  have coeff (n : Nat) (j : Slot) : W n j = movePoint c (V n j) := by
    induction n using Nat.strong_induction_on generalizing j with
    | ind n ih =>
      cases n with
      | zero => rfl
      | succ n =>
        change series _ _ _ (n+1) j = movePoint c (series _ _ _ (n+1) j)
        rw [series_succ,series_succ,shift_rhs]
        have h := shift_eval c V W (rhs d j) n (fun k hk => ih k (Nat.lt_succ_of_le hk))
        funext x
        exact congrArg (fun v : Field => v x/((n:ℂ)+1)) h
  apply tsum_congr
  intro n
  exact congrArg (fun f : Field => t^n*f z) (coeff n i)

def uncentered (north : Bool) := background h (freeVelocity north) (extrinsic north)

private theorem free_translate (c : Point) (h0 D0 : Point → Tensor) (i j : I) :
    (fun p => freeMetric (fun z => h0 (c+z)) (fun z => D0 (c+z)) p i j) =
    moveProfile c (fun p => freeMetric h0 D0 p i j) := by
  funext p
  simp [freeMetric,moveProfile]


private theorem shift_deriv (c : Point) (f : Profile) (p v : Cylinder) :
    fderiv ℂ (moveProfile c f) p v = fderiv ℂ f (((0:ℂ),c)+p) v :=
  congrArg (fun (L : Cylinder →L[ℂ] ℂ) => L v)
    (fderiv_comp_add_left (𝕜 := ℂ) (f := f) (x := p) ((0:ℂ),c))

private theorem bg_ext (a b : Background) (hm : a.metric=b.metric) (hi : a.inv=b.inv)
    (hc : a.conn=b.conn) (hs : a.scalar=b.scalar) (hv : a.velocity=b.velocity)
    (ht : a.tangential=b.tangential) (hL : a.cosmological=b.cosmological) : a=b := by
  cases a; cases b; congr

private theorem translate_background (north : Bool) (y : I → ℝ) :
    prescribed north y = moveBackground (embed y) (uncentered north) := by
  let c := embed y
  let g := freeMetric h (freeVelocity north)
  let g' := freeMetric (fun z => h (c+z)) (fun z => freeVelocity north (c+z))
  have hg (i j) : (fun p => g' p i j) = moveProfile c (fun p => g p i j) := free_translate .. 
  have hgp (p : Cylinder) : g' p = g (((0:ℂ),c)+p) := by funext i j; exact congrFun (hg i j) p
  have hc (k i j) : (fun p => ga g' p k i j) = moveProfile c (fun p => ga g p k i j) := by
    funext p
    have ht (a b l : I) : tangD l (fun q => g' q a b) p =
        tangD l (fun q => g q a b) (((0:ℂ),c)+p) := by
      unfold tangD; rw [hg]; exact shift_deriv .. 
    simp only [ga,tr2,moveProfile,ht]
    rw [hgp]
  apply bg_ext
  · funext i j; exact hg i j
  · funext i j p; exact congrArg (fun m => inverse m i j) (hgp p)
  · funext k i j; exact hc k i j
  · change leafScalar g' = moveProfile c (leafScalar g)
    funext p
    have hpt (k a b) := congrFun (hc k a b) p
    have ht (k a b l : I) : tangD l (fun q => ga g' q k a b) p =
        tangD l (fun q => ga g q k a b) (((0:ℂ),c)+p) := by
      unfold tangD; rw [hc]; exact shift_deriv ..
    simp only [leafScalar,tr2,ht,hpt,hgp,moveProfile]
  · funext i j p
    change tr2 (fun k => inverse (g' p) i k * radialD (fun q => g' q k j) p)/2 =
      tr2 (fun k => inverse (g (((0:ℂ),c)+p)) i k * radialD (fun q => g q k j) (((0:ℂ),c)+p))/2
    have hd (k a : I) : radialD (fun q => g' q k a) p =
        radialD (fun q => g q k a) (((0:ℂ),c)+p) := by
      unfold radialD; rw [hg]; exact shift_deriv ..
    simp only [hd]
    rw [hgp]
  · rfl
  · rfl


/-- A single field on each stereographic plane, independent of the centers
chosen for its local convergence proofs. -/
def planeSolution (north : Bool) := canonical (uncentered north) (seedCorner north 0)

theorem chart_recenter (north : Bool) (y : I → ℝ) (t : ℂ) (i : Slot) (z : Point) :
    canonical (prescribed north y) (seedCorner north y) t i z =
    planeSolution north t i (shift y z) := by
  have zero : embed 0 = 0 := by funext a; simp [embed]
  have hi : seedCorner north y = fun j => movePoint (embed y) (seedCorner north 0 j) := by
    funext j x
    cases j <;> simp [seedCorner,movePoint,shift,zero]
  rw [translate_background,hi]
  exact canonical_translate (embed y) (uncentered north) (seedCorner north 0) t i z

theorem same_chart_overlap (north : Bool) (x y : I → ℝ) (z w : Point)
    (h : shift x z = shift y w) (t : ℂ) (i : Slot) :
    canonical (prescribed north x) (seedCorner north x) t i z =
    canonical (prescribed north y) (seedCorner north y) t i w := by
  rw [chart_recenter,chart_recenter,h]
end Treelabs.SeedCharts
