import TimeSeed
noncomputable section
namespace Treelabs.TimeInitial
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedCharts Treelabs.CollarFields
open Treelabs.InversionGerm Treelabs.GermPullback Treelabs.GermConstraints
open Treelabs.TransitionDerivative Treelabs.BackgroundOverlap Treelabs.RadialGauss
open Treelabs.EvolutionProgram Treelabs.SeedGeometry Treelabs.SpatialNaturality Treelabs.InitialRestriction
open Treelabs.TimeForms Treelabs.TimeMatrix Treelabs.TimeCandidate Treelabs.TimeEquations Treelabs.TimeSeed
open Treelabs.SeedTime Treelabs.RadialMomentum Filter
open Treelabs.InitialConstraints (data)
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

/-! Initial values of the transported development. -/
theorem ifn {α : Type} (p : Prop) [Decidable p] (h : ¬p) (a b : α) : (if p then a else b)=b :=
  by simp [h]
def wt (z : Nagumo.Point) : ℂ := 4/(b z^2)
theorem wt_transform (z : Nagumo.Point) (hu : t z≠0) (hb : b z≠0) :
    (-det (jac z))*wt (invert z)=wt z := by
  rw [jacobian_determinant z hu]
  have h : b (invert z)=b z/t z := by
    unfold b; rw [inverse_radius z hu]; field_simp; ring
  unfold wt; rw [h]; field_simp
theorem regular_pt (y : I → ℝ) (hu : t (embed y)≠0) :
    ∀ᶠ p : Event in 𝓝 0, t (shiftX y p.2)≠0 ∧ b (shiftX y p.2)≠0 := by
  let z := fun p : Event => shiftX y p.2
  have zz : ContinuousAt z 0 := continuousAt_const.add ((angularMap.comp (ContinuousLinearMap.snd ℂ ℂ X)).continuous.continuousAt)
  have T : ContinuousAt t (z 0) := by unfold t; fun_prop
  have t0 : t (z 0)≠0 := nonzero y hu
  have b0 : b (z 0)≠0 := by simpa [z,shiftX,shift] using (center_data y)
  exact ((T.comp zz).eventually_ne t0).and (((continuousAt_const.add T).comp zz).eventually_ne b0)
theorem unit_data (n : Bool) (y : I → ℝ) : data n y .volume*data n y .invVolume=1 := by
  have h : state n y .volume*state n y .invVolume=1 := by
    apply Subtype.ext; apply Germ.coe_eq.mpr
    filter_upwards [TimeGauge.reciprocal_volume n y] with p hp; exact hp
  have e := congrArg restrict h
  rwa [map_mul,map_one,seed_data,seed_data] at e
theorem electric_zero (n : Bool) (y : I → ℝ) (j : I) : data n y (.electric j.succ)=0 := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun p => ifn _ (Fin.succ_ne_zero j) _ _
/-- The area two-form of the coordinate plane. -/
def ε : Leaf := !![0,1;-1,0]
theorem mag_entry (n : Bool) (y : I → ℝ) (i j : Axis) : data n y (.magnetic i j)=
    if i=1 ∧ j=2 then data n y (.magnetic 1 2) else if i=2 ∧ j=1 then -data n y (.magnetic 1 2) else 0 := by
  split_ifs with h1 h2
  · rw [h1.1,h1.2]
  · rw [h2.1,h2.2]; apply Subtype.ext; apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun p => by
      change initial n y (.magnetic 2 1) p.2= -initial n y (.magnetic 1 2) p.2
      simp [initial]
  · apply Subtype.ext; apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun p => by
      change (if i=1 ∧ j=2 then _ else if i=2 ∧ j=1 then _ else (0:ℂ))=0
      rw [ifn _ h1,ifn _ h2]
theorem mag_block (n : Bool) (y : I → ℝ) : Fm (data n y)=blockK 0 0 (data n y (.magnetic 1 2) • ε) := by
  apply Matrix.ext; intro i j
  change data n y (.magnetic i j)=_
  rw [mag_entry]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rw [ifn _ (by decide),ifn _ (by decide)]; rfl
  · rw [ifn _ (fun h => absurd h.1 (by decide)),ifn _ (fun h => absurd h.1 (by decide))]; rfl
  · rw [ifn _ (fun h => absurd h.2 (by decide)),ifn _ (fun h => absurd h.2 (by decide))]; rfl
  · change _=data n y (.magnetic 1 2)*ε i j
    fin_cases i <;> fin_cases j <;> simp [ε]
theorem eps_law (M : Leaf) : Mᵀ*ε*M=M.det • ε := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [ε,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two] <;> ring

section
variable (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0)
local notation "φ" => (SeedTransition.m y hu)
local notation "μ" => (SeedTransition.matrixMap y hu)
local notation "Jc" => (J y hu)
local notation "Kc" => (SeedTransition.back y hu n)
local notation "Hc" => (H y hu)
local notation "Pc" => (P n y hu)
local notation "σc" => (σ y hu)
local notation "τc" => (σi n y hu)
local notation "D'" => (data (!n) (opposite y))
local notation "Dn" => (data n y)
local notation "U'" => (U (!n) (opposite y))
local notation "Un" => (U n y)

/-- The development of the opposite chart, transported through the inversion. -/
def cand : Slot → A := transport φ Hc Pc σc τc (state (!n) (opposite y))

theorem restrict_pull (a : A) : restrict (φ a)=φ (restrict a) := by
  obtain ⟨f,hf,rfl⟩ := represented a
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun p => rfl
theorem restrict_J : (Jc).map restrict=Jc := by apply Matrix.ext; intro a b; rfl
theorem restrict_K : (Kc).map restrict=Kc := by
  have h : (Kc*Jc).map restrict=(1:Leaf).map restrict :=
    congrArg (fun M : Leaf => M.map restrict) (SeedTransition.inverse_j y hu n).1
  have e : (Kc).map restrict*Jc=1 := by
    rw [show (Kc*Jc).map restrict=(Kc).map restrict*(Jc).map restrict from map_mul restrict.mapMatrix _ _,restrict_J,
      show (1:Leaf).map restrict=1 from map_one restrict.mapMatrix] at h
    exact h
  calc (Kc).map restrict=(Kc).map restrict*(Jc*Kc) := by rw [(SeedTransition.inverse_j y hu n).2,Matrix.mul_one]
    _=Kc := by rw [← Matrix.mul_assoc,e,Matrix.one_mul]
theorem restrict_H : (Hc).map restrict=Hc := by rw [H,extend_map,restrict_J]
theorem restrict_P : (Pc).map restrict=Pc := by rw [P,extend_map,restrict_K]
theorem restrict_σ : restrict σc=σc := by
  change restrict (-(Jc).det)= -(Jc).det
  rw [map_neg,RingHom.map_det,RingHom.mapMatrix_apply,restrict_J]
theorem restrict_τ : restrict τc=τc := by
  change restrict (-(Kc).det)= -(Kc).det
  rw [map_neg,RingHom.map_det,RingHom.mapMatrix_apply,restrict_K]
theorem map_comm (M : Spatial) : (M.map φ).map restrict=(M.map restrict).map φ := by
  apply Matrix.ext; intro i j; exact restrict_pull y hu _
theorem cov_restrict (M : Spatial) : (Hcᵀ*M.map φ*Hc).map restrict=Hcᵀ*(M.map restrict).map φ*Hc := by
  rw [mp_mul,mp_mul,mp_tr,restrict_H,map_comm]
theorem con_restrict (M : Spatial) : (Pc*M.map φ*Pcᵀ).map restrict=Pc*(M.map restrict).map φ*Pcᵀ := by
  rw [mp_mul,mp_mul,mp_tr,restrict_P,map_comm]
/-- Restriction to the initial slice commutes with tensorial transport. -/
theorem restrict_transport (u : Slot → A) (s : Slot) :
    restrict (transport φ Hc Pc σc τc u s)=transport φ Hc Pc σc τc (fun s => restrict (u s)) s := by
  cases s with
  | metric i j => exact congrFun (congrFun (cov_restrict y hu (Gm u)) i) j
  | inv i j => exact congrFun (congrFun (con_restrict n y hu (Vm u)) i) j
  | second i j => exact congrFun (congrFun (cov_restrict y hu (Km u)) i) j
  | spatial a i j =>
    change restrict (d (sp a) _)=d (sp a) _
    rw [spatial_derivative]
    exact congrArg (d (sp a)) (congrFun (congrFun (cov_restrict y hu (Gm u)) i) j)
  | magnetic i j => exact congrFun (congrFun (cov_restrict y hu (Fm u)) i) j
  | electric i =>
    have rp (c : Axis) : restrict (Pc i c)=Pc i c := congrFun (congrFun (restrict_P n y hu) i) c
    change restrict (σc*(Pc *ᵥ fun c => φ (u (.electric c))) i)=
      σc*(Pc *ᵥ fun c => φ (restrict (u (.electric c)))) i
    simp only [Matrix.mulVec,dotProduct,map_mul,map_sum,restrict_σ,rp,restrict_pull]
  | volume =>
    change restrict (σc*φ (u .volume))=σc*φ (restrict (u .volume))
    rw [map_mul,restrict_σ,restrict_pull]
  | invVolume =>
    change restrict (τc*φ (u .invVolume))=τc*φ (restrict (u .invVolume))
    rw [map_mul,restrict_τ,restrict_pull]

/-! ### Collar agreement on the initial slice -/
theorem z_law : φ (U' .z)=Un .z := congrFun (CollarAgreement.collar_agreement n y hu) .z
theorem v_law : φ (U' .v)=Un .v := congrFun (CollarAgreement.collar_agreement n y hu) .v
theorem tau_law : φ (U' .tau)=Un .tau := congrFun (CollarAgreement.collar_agreement n y hu) .tau
theorem w_law (i : I) : (∑ a, Jc a i*φ (U' (.w a)))=Un (.w i) :=
  congrFun (CollarAgreement.collar_agreement n y hu) (.w i)
theorem cov_extend (q : Leaf) : Hcᵀ*(extend q).map φ*Hc=extend (Jcᵀ*μ q*Jc) := by
  rw [H,extend_transpose,extend_map,extend_mul,extend_mul]; rfl
theorem con_extend (q : Leaf) : Pc*(extend q).map φ*Pcᵀ=extend (Kc*μ q*Kcᵀ) := by
  rw [P,extend_transpose,extend_map,extend_mul,extend_mul]; rfl
theorem Q_law : Jcᵀ*μ (CollarTerms.Q (!n) (opposite y))*Jc=CollarTerms.Q n y := by
  rw [show CollarTerms.Q (!n) (opposite y)=U' .z • CollarBackground.g (!n) (opposite y) from
      (CollarBackground.metric_split (!n) (opposite y)).1,
    show CollarTerms.Q n y=Un .z • CollarBackground.g n y from (CollarBackground.metric_split n y).1,
    CollarAgreement.mm_smul,Matrix.mul_smul,Matrix.smul_mul,z_law,CollarAgreement.hG n y hu]
theorem W_law : Kc*μ (CollarTerms.W (!n) (opposite y))*Kcᵀ=CollarTerms.W n y := by
  have im : μ (CollarBackground.v (!n) (opposite y))=Jc*CollarBackground.v n y*Jcᵀ :=
    (SeedTransition.inverse_metric y hu n).symm
  have kj := (SeedTransition.inverse_j y hu n).1
  have jk : Jcᵀ*Kcᵀ=1 := by rw [← Matrix.transpose_mul,kj,Matrix.transpose_one]
  have c : Kc*(Jc*CollarBackground.v n y*Jcᵀ)*Kcᵀ=CollarBackground.v n y := by
    calc Kc*(Jc*CollarBackground.v n y*Jcᵀ)*Kcᵀ=(Kc*Jc)*CollarBackground.v n y*(Jcᵀ*Kcᵀ) := by
          simp only [Matrix.mul_assoc]
      _=_ := by rw [kj,jk,Matrix.one_mul,Matrix.mul_one]
  rw [show CollarTerms.W (!n) (opposite y)=U' .v • CollarBackground.v (!n) (opposite y) from
      (CollarBackground.metric_split (!n) (opposite y)).2,
    show CollarTerms.W n y=Un .v • CollarBackground.v n y from (CollarBackground.metric_split n y).2,
    CollarAgreement.mm_smul,Matrix.mul_smul,Matrix.smul_mul,v_law,im,c]
theorem metric_data : Hcᵀ*(Gm D').map φ*Hc=Gm Dn := by
  rw [show Gm D'=extend (CollarTerms.Q (!n) (opposite y)) from (init_blocks (!n) (opposite y)).1,cov_extend,Q_law]
  exact ((init_blocks n y).1).symm
theorem inverse_data : Pc*(Vm D').map φ*Pcᵀ=Vm Dn := by
  rw [show Vm D'=extend (CollarTerms.W (!n) (opposite y)) from (init_blocks (!n) (opposite y)).2,con_extend,W_law]
  exact ((init_blocks n y).2).symm
theorem tr_law : φ (CollarTerms.W (!n) (opposite y)*CollarTerms.T0 (!n) (opposite y)).trace=
    (CollarTerms.W n y*CollarTerms.T0 n y).trace := by
  have e1 : CollarAgreement.Bm (CollarOverlap.candidate n y hu) (CollarBackground.bg n y)=
      CollarTerms.W n y*CollarTerms.T0 n y := by
    rw [CollarAgreement.Bm_eq,CollarAgreement.Rm_eq,
      show CollarOverlap.candidate n y hu .v=Un .v from v_law n y hu]
    exact congrArg (fun X : Leaf => X*CollarTerms.T0 n y) (CollarBackground.metric_split n y).2.symm
  have e2 : CollarAgreement.Bm U' (CollarBackground.bg (!n) (opposite y))=
      CollarTerms.W (!n) (opposite y)*CollarTerms.T0 (!n) (opposite y) := by
    rw [CollarAgreement.Bm_eq,CollarAgreement.Rm_eq]
    exact congrArg (fun X : Leaf => X*CollarTerms.T0 (!n) (opposite y))
      (CollarBackground.metric_split (!n) (opposite y)).2.symm
  have h := CollarAgreement.trB n y hu
  rw [e1,e2] at h
  exact h.symm
theorem T_law : Jcᵀ*μ (CollarTerms.T (!n) (opposite y))*Jc=CollarTerms.T n y := by
  rw [CollarTerms.tangent_form,CollarTerms.tangent_form,map_add,CollarAgreement.mm_smul,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,← CollarAgreement.hT n y hu,Q_law,map_mul,map_sub,
    CollarAgreement.map_half y hu,tau_law,tr_law]
theorem blockK_cov (a : I → A) (Tm : Leaf) :
    Hcᵀ*(blockK a a Tm).map φ*Hc=
      blockK (Jcᵀ *ᵥ fun i => φ (a i)) (Jcᵀ *ᵥ fun i => φ (a i)) (Jcᵀ*μ Tm*Jc) := by
  have b00 (a b : I → A) (T : Leaf) : blockK a b T 0 0=0 := rfl
  have b0s (a b : I → A) (T : Leaf) (j : I) : blockK a b T 0 j.succ=a j := rfl
  have bs0 (a b : I → A) (T : Leaf) (j : I) : blockK a b T j.succ 0=b j := rfl
  have bss (a b : I → A) (T : Leaf) (j k : I) : blockK a b T j.succ k.succ=T j k := rfl
  apply Matrix.ext; intro i j
  have S (i j : Axis) : (Hcᵀ*(blockK a a Tm).map φ*Hc) i j=
      ∑ l, (∑ k, Hc k i*φ (blockK a a Tm k l))*Hc l j := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply]
  rw [S]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp only [split3,H,e00,e0s,es0,ess,b00,b0s,bs0,bss,map_zero,mul_zero,zero_mul,mul_one,one_mul,add_zero,
      zero_add,Finset.sum_const_zero]
  · simp only [split3,H,e00,e0s,es0,ess,b00,b0s,bs0,bss,map_zero,mul_zero,zero_mul,mul_one,one_mul,add_zero,
      zero_add,Finset.sum_const_zero,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp only [split3,H,e00,e0s,es0,ess,b00,b0s,bs0,bss,map_zero,mul_zero,zero_mul,mul_one,one_mul,add_zero,
      zero_add,Finset.sum_const_zero,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  · simp only [split3,H,e00,e0s,es0,ess,b00,b0s,bs0,bss,map_zero,mul_zero,zero_mul,mul_one,one_mul,add_zero,
      zero_add,Finset.sum_const_zero,Matrix.mul_apply,Matrix.transpose_apply,SeedTransition.mm,Matrix.map_apply]
theorem second_data : Hcᵀ*(Km D').map φ*Hc=Km Dn := by
  have sk (n : Bool) (y : I → ℝ) :
      Km (data n y)=blockK (CollarTerms.w n y) (CollarTerms.w n y) (CollarTerms.T n y) := by
    apply Matrix.ext; intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  have wl : (Jcᵀ *ᵥ fun i => φ (CollarTerms.w (!n) (opposite y) i))=CollarTerms.w n y := by
    funext i; exact w_law n y hu i
  rw [sk,sk,blockK_cov,wl,T_law]
theorem volume_data : σc*φ (D' .volume)=Dn .volume := by
  have hz : φ (lift (slice (!n) (opposite y) .z) (joint_collar (!n) (opposite y) .z))=
      lift (slice n y .z) (joint_collar n y .z) := z_law n y hu
  have ez : (fun p : Event => slice (!n) (opposite y) .z (transitionF y p).2) =ᶠ[𝓝 0]
      (fun p : Event => slice n y .z p.2) := Germ.coe_eq.mp (congrArg Subtype.val hz)
  rw [σ,Matrix.det_fin_two]; apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [regular_pt y hu,ez] with p hr hp
  have hp' : slice (!n) (opposite y) .z (transitionF y p).2=slice n y .z p.2 := hp
  change (-det (jac (shiftX y p.2)))*(slice (!n) (opposite y) .z (transitionF y p).2*
    wt (shiftX (opposite y) (step y p.2)))=slice n y .z p.2*wt (shiftX y p.2)
  rw [hp',opp_shift]
  linear_combination slice n y .z p.2*wt_transform _ hr.1 hr.2
theorem ivol_data : τc*φ (D' .invVolume)=Dn .invVolume := by
  have u' := congrArg φ (unit_data (!n) (opposite y))
  rw [map_mul,map_one] at u'
  have un := unit_data n y
  have vd := volume_data n y hu
  have st := (frame n y hu).unit
  linear_combination (-(τc*φ (D' .invVolume)))*un-(τc*φ (D' .invVolume)*Dn .invVolume)*vd+
    (Dn .invVolume*φ (D' .volume)*φ (D' .invVolume))*st+Dn .invVolume*u'
theorem electric_data (i : Axis) : σc*(Pc *ᵥ fun c => φ (D' (.electric c))) i=Dn (.electric i) := by
  have fl := (FluxTransition.initial_maxwell_flux_overlap n y hu).1
  simp only [Matrix.mulVec,dotProduct,split3,electric_zero,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [P,e00,one_mul]; exact fl
  · rw [P,es0,zero_mul,mul_zero,electric_zero]
theorem magnetic_data : Hcᵀ*(Fm D').map φ*Hc=Fm Dn := by
  have fl : φ (D' (.magnetic 1 2))*(Jc).det=Dn (.magnetic 1 2) :=
    (mul_comm _ _).trans (FluxTransition.initial_maxwell_flux_overlap n y hu).2
  have ez : (fun i : I => φ ((0 : I → A) i))=0 := by funext i; exact map_zero φ
  have em : μ ε=ε := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [ε,SeedTransition.mm]
  rw [mag_block,mag_block,blockK_cov,ez,Matrix.mulVec_zero,CollarAgreement.mm_smul,em,Matrix.mul_smul,
    Matrix.smul_mul,eps_law,smul_smul,fl]
theorem spatial_data (a i j : Axis) : d (sp a) ((Hcᵀ*(Gm D').map φ*Hc) i j)=Dn (.spatial a i j) := by
  rw [metric_data]
  exact derivative_lift a (initial n y (.metric i j)) (initial_analytic n y (.metric i j))
/-- The transported initial data are the initial data of the target chart. -/
theorem data_transport (s : Slot) : transport φ Hc Pc σc τc D' s=Dn s := by
  cases s with
  | metric i j => exact congrFun (congrFun (metric_data n y hu) i) j
  | inv i j => exact congrFun (congrFun (inverse_data n y hu) i) j
  | second i j => exact congrFun (congrFun (second_data n y hu) i) j
  | spatial a i j => exact spatial_data n y hu a i j
  | magnetic i j => exact congrFun (congrFun (magnetic_data n y hu) i) j
  | electric i => exact electric_data n y hu i
  | volume => exact volume_data n y hu
  | invVolume => exact ivol_data n y hu
theorem initial_agreement (s : Slot) : restrict (cand n y hu s)=Dn s := by
  rw [cand,restrict_transport,
    show (fun s => restrict (state (!n) (opposite y) s))=D' from funext (seed_data _ _)]
  exact data_transport n y hu s
/-- The Gaussian proper-time developments of the two stereographic charts
agree on every chart overlap: the opposite development, transported with the
tensor laws of the inversion, is the development of the given chart. -/
theorem time_agreement : cand n y hu=state n y :=
  ChartUniqueness.time_unique n y _ (initial_agreement n y hu)
    (transport_evolution (frame n y hu) (solution (!n) (opposite y)))
end
end Treelabs.TimeInitial
