import ChartElectrovac
noncomputable section
namespace Treelabs.RealChart
open Treelabs.AnalyticGerms Treelabs.GermConstraints Treelabs.Directions Treelabs.Curvature Treelabs.SeedSignature
open Treelabs.SeedGeometry Treelabs.SpatialEinstein Treelabs.SeedCharts Treelabs.RealTime Treelabs.SeedTime Filter
open scoped Topology Matrix BigOperators
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
abbrev R := Germ (𝓝 (0:RealEvent)) ℂ
abbrev Mat := Matrix Index Index R
def rc (c : ℂ) : R := Germ.ofFun (fun _ => c)
private theorem includes : Tendsto includeReal (𝓝 0) (𝓝 0) := by simpa using includeReal.continuous.tendsto (0:RealEvent)
private def read (a : Raw) : R := Germ.map' (fun f => f ∘ includeReal) (fun _ _ h => h.comp_tendsto includes) a
def slice : A →+* R where
  toFun a := read a.1
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by obtain ⟨_,_,rfl⟩ := represented a; obtain ⟨_,_,rfl⟩ := represented b; rfl
  map_mul' a b := by obtain ⟨_,_,rfl⟩ := represented a; obtain ⟨_,_,rfl⟩ := represented b; rfl
def axisR : Index → RealEvent := Fin.cases (1,0) (fun i => (0,Pi.single i 1))
private theorem axisC (i : Index) : includeReal (axisR i)=coordinate i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · apply Prod.ext; · rfl
    · funext k; fin_cases k <;> simp [axisR,includeReal,liftSpace,coordinate,dt]
  · apply Prod.ext; · rfl
    · funext k; change ((((Pi.single j 1 : Fin 3 → ℝ) k):ℝ):ℂ)=(Pi.single j 1 : Fin 3 → ℂ) k
      by_cases h : k=j <;> simp [h,Pi.single_eq_of_ne]
/-- Actual four real coordinate derivatives, acting on germs on R × R³. -/
def partialR (i : Index) (a : R) : R :=
  Germ.map' (fun f p => fderiv ℝ f p (axisR i)) (fun f g h => by
    filter_upwards [h.eventuallyEq_nhds] with p hp
    exact congrArg (fun l : RealEvent →L[ℝ] ℂ => l (axisR i)) hp.fderiv_eq) a
theorem real_chain (i : Index) (a : A) : slice (coordD i a)=partialR i (slice a) := by
  obtain ⟨f,hf,rfl⟩ := represented a
  apply Germ.coe_eq.mpr
  filter_upwards [includes hf.eventually_analyticAt] with p hp
  change fderiv ℂ f (includeReal p) (coordinate i)=fderiv ℝ (f ∘ includeReal) p (axisR i)
  rw [((hp.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp p includeReal.hasFDerivAt).fderiv]
  change _=fderiv ℂ f (includeReal p) (includeReal (axisR i))
  rw [axisC]
def matrixR (a : Tensor2) : Mat := a.map slice
def lc (g v : Mat) (j : Index) : Mat := Matrix.of fun i k =>
  ∑ a, v i a*(rc (1/2)*(partialR j (g a k)+partialR k (g a j)-partialR a (g j k)))
def curv (C : Index → Mat) (a b : Index) : Mat :=
  (Matrix.of fun i j => partialR a (C b i j)-partialR b (C a i j)) + C a*C b-C b*C a
def ricci (g v : Mat) (i j : Index) :=
  ∑ u, ∑ a, v u a*(g*curv (lc g v) a j) u i
def pairR (v F : Mat) (i j : Index) := ∑ a,∑ b,v a b*F i a*F j b
def stress (g v F : Mat) (i j : Index) := 2*pairR v F i j-rc (1/2)*g i j*(∑ a,∑ b,v a b*pairR v F a b)
private theorem christoffel (g v : Tensor2) (i : Index) :
    matrixR (connection g v i)=lc (matrixR g) (matrixR v) i := by
  apply Matrix.ext; intro a b
  simp only [matrixR,Matrix.map_apply,connection,lower,lc,Matrix.of_apply,map_sum,map_mul,map_add,map_sub,real_chain]
  rfl
private theorem Riemann (g v : Tensor2) (i j : Index) :
    matrixR (riemann (connection g v) i j)=curv (lc (matrixR g) (matrixR v)) i j := by
  rw [show lc (matrixR g) (matrixR v)=(fun a => matrixR (connection g v a)) from funext (fun a => (christoffel g v a).symm)]
  apply Matrix.ext; intro k l
  simp only [matrixR,riemann,md,bracket,curv,Matrix.mul_apply,Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.of_apply,map_add,map_sub,map_mul,map_sum,real_chain]; abel
private theorem Ricci (g v : Tensor2) (i j : Index) :
    slice (ric v (loweredR g (connection g v)) i j)=ricci (matrixR g) (matrixR v) i j := by
  unfold ricci
  rw [show curv (lc (matrixR g) (matrixR v))=(fun a b => matrixR (riemann (connection g v) a b)) from funext (fun a => funext (fun b => (Riemann g v a b).symm))]
  simp only [ric,sectionR,contract,Matrix.trace,loweredR,Matrix.of_apply,
    Matrix.diag_apply,matrixR,Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul]
private theorem stressR (g v F : Tensor2) (i j : Index) :
    slice (source g v F i j)=stress (matrixR g) (matrixR v) (matrixR F) i j := by
  simp only [source,stress,normF,pair,pairR,matrixR,Matrix.map_apply,map_sub,map_mul,map_sum,map_ofNat]; rfl
def metric (n : Bool) (y : I → ℝ) := matrixR (SeedGeometry.block (G n y))
def inv (n : Bool) (y : I → ℝ) := matrixR (SeedGeometry.block (V n y))
def field (n : Bool) (y : I → ℝ) := matrixR (form (state n y))
def volume (n : Bool) (y : I → ℝ) := slice (state n y .volume)
theorem real_einstein (n : Bool) (y : I → ℝ) (i j : Index) :
    let g := metric n y
    let v := inv n y
    ricci g v i j=rc (-3)*g i j+stress g v (field n y) i j := by
  have e := congrArg slice (ChartElectrovac.seed_full_einstein n y i j)
  rw [Ricci,map_add,map_mul,stressR] at e; exact e
theorem real_maxwell (n : Bool) (y : I → ℝ) :
    let F := field n y
    let v := inv n y
    let density := volume n y • (v*F*v.transpose)
    (∀ a b c, partialR a (F b c)+partialR b (F c a)+partialR c (F a b)=0) ∧
      ∀ j,(∑ a,partialR a (density a j))=0 := by
  let u := state n y
  let F := form u
  let v := SeedGeometry.block (V n y)
  have h := MaxwellField.seed_maxwell_equations n y
  constructor
  · intro a b c; have e := congrArg slice (h.2.1 a b c)
    rw [map_add,map_add,real_chain,real_chain,real_chain,map_zero] at e; exact e
  · intro j
    have e := congrArg slice (h.2.2.2 j)
    simp only [map_sum,real_chain,map_zero] at e
    have den (a b : Index) : slice (MaxwellField.raisedDensity (u .volume) v F a b)=
        (volume n y • (inv n y*field n y*(inv n y).transpose)) a b := by
      simp only [volume,inv,field,matrixR,MaxwellField.raisedDensity,Matrix.smul_apply,smul_eq_mul,
        Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,map_mul,map_sum]; rfl
    change (∑ a,partialR a (slice (MaxwellField.raisedDensity (u .volume) v F a j)))=0 at e
    simpa only [den] using e
/-- Complex coefficient notation for a field that locally takes real values. -/
def valuesReal (a : R) : Prop := a.liftOn (fun f => ∀ᶠ p : RealEvent in 𝓝 0, (f p).im=0)
  (fun _ _ e => propext (eventually_congr (e.mono fun _ h => by rw [h])))
private theorem real_const (c : ℝ) : valuesReal (rc c) := Eventually.of_forall fun _ => Complex.ofReal_im _
private theorem real_neg {a : R} (ha : valuesReal a) : valuesReal (-a) := by
  induction a using Germ.inductionOn with | _ f =>
  filter_upwards [show ∀ᶠ p in 𝓝 (0:RealEvent), (f p).im=0 from ha] with p h
  change (-(f p)).im=0; simp [h]
private theorem real_add {a b : R} (ha : valuesReal a) (hb : valuesReal b) : valuesReal (a+b) := by
  induction a using Germ.inductionOn with | _ f =>
  induction b using Germ.inductionOn with | _ g =>
  filter_upwards [show ∀ᶠ p in 𝓝 (0:RealEvent),(f p).im=0 from ha,
    show ∀ᶠ p in 𝓝 (0:RealEvent),(g p).im=0 from hb] with p h k
  simp [h,k]
private theorem real_mul {a b : R} (ha : valuesReal a) (hb : valuesReal b) : valuesReal (a*b) := by
  induction a using Germ.inductionOn with | _ f =>
  induction b using Germ.inductionOn with | _ g =>
  filter_upwards [show ∀ᶠ p in 𝓝 (0:RealEvent),(f p).im=0 from ha,
    show ∀ᶠ p in 𝓝 (0:RealEvent),(g p).im=0 from hb] with p h k
  simp [Complex.mul_im,h,k]
theorem real_components (n : Bool) (y : I → ℝ) :
    ∀ i j, valuesReal (metric n y i j) ∧ valuesReal (inv n y i j) ∧ valuesReal (field n y i j) := by
  let u := state n y
  have hU (a : EvolutionProgram.Slot) : valuesReal (slice (u a)) := by
    apply Eventually.of_forall; intro p
    have hh := TimeEvolution.solution_real (-3) (initial n y) (initial_real n y) a (includeReal p)
    have starP : star (includeReal p)=includeReal p := by
      apply Prod.ext; · exact Complex.conj_ofReal _
      · funext i; exact Complex.conj_ofReal _
    rw [starP] at hh; exact Complex.conj_eq_iff_im.mp hh.symm
  have t (i : EvolutionProgram.Axis) : valuesReal (slice (temporal u i)) := by
    simp only [temporal,MaxwellEvolution.tri,map_neg,map_mul,map_add]
    exact real_neg (real_mul (hU _) (real_add (real_add (real_mul (hU _) (hU _)) (real_mul (hU _) (hU _))) (real_mul (hU _) (hU _))))
  have zero : valuesReal (0:R) := real_const 0
  have minus : valuesReal (slice (-1:A)) := by rw [map_neg,map_one]; exact real_neg (real_const 1)
  intro a b; refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · exact ⟨minus,minus,zero⟩
  · exact ⟨zero,zero,t b⟩
  · refine ⟨zero,zero,?_⟩
    change valuesReal (slice (-temporal u a)); rw [map_neg]; exact real_neg (t a)
  · exact ⟨hU _,hU _,hU _⟩
theorem real_inverse (n : Bool) (y : I → ℝ) : metric n y*inv n y=1 := by
  let q := SeedGeometry.block (G n y)
  let v := SeedGeometry.block (V n y)
  have h : q*v=1 := block_inv _ _ (metric_facts n y).2.2.1
  exact (map_mul slice.mapMatrix q v).symm.trans ((congrArg slice.mapMatrix h).trans (map_one _))

/-- One chart near each real center, with the field equations explicitly
computed on four real coordinates and the three positive spatial directions. -/
theorem chart_electrovac (n : Bool) (y : I → ℝ) :
    let g := metric n y
    let v := inv n y
    let F := field n y
    let density := volume n y • (v*F*v.transpose)
    g*v=1 ∧ (∀ i j, valuesReal (g i j) ∧ valuesReal (v i j) ∧ valuesReal (F i j)) ∧
      (∀ᶠ p : RealEvent in 𝓝 0, (∀ i j, spatial n y p i j=spatial n y p j i) ∧
        ∀ w : Space, w≠0 → 0<quad (spatial n y p) w) ∧
      (∀ i j, ricci g v i j=rc (-3)*g i j+stress g v F i j) ∧
      (∀ a b c, partialR a (F b c)+partialR b (F c a)+partialR c (F a b)=0) ∧
      ∀ j,(∑ a,partialR a (density a j))=0 :=
  ⟨real_inverse n y,real_components n y,seed_signature n y,real_einstein n y,real_maxwell n y⟩
end Treelabs.RealChart
