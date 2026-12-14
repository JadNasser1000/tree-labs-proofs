import R3.Shared

noncomputable section
open Finset ComplexConjugate
namespace R3.Magic.Certificate

/-- Weyl expectations, with shifts indexed as in amp. -/
def table (u : State) (w : Label) : ℂ := amp u w.1 w.2

lemma table_zero (u : State) : table u 0 = (energy u : ℂ) := by
  simp [table, amp, phase, dot, energy, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

lemma table_inverse (u : State) (a x : QP) :
    (∑ b, table u (a,b) * conj (phase x b)) =
    conj (u x) * u (x+a) * (3:ℂ)^2 := by
  unfold table amp
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, phase_diff, ← mul_sum, orth, sub_eq_zero]
  simp

lemma table_balanced {u v : State} (h : table u = table v) (x y : QP) :
    conj (u x) * u y = conj (v x) * v y := by
  have e := table_inverse u (y-x) x
  rw [h, table_inverse, add_sub_cancel] at e
  exact (mul_right_cancel₀ (by norm_num : (3:ℂ)^2 ≠ 0) e).symm

/-- A phased relabeling of the coordinates of the Weyl table. -/
def Covariant (T : State → State) : Prop :=
  ∃ (σ : Label → Label) (ψ : Label → F), Function.Injective σ ∧ σ 0 = 0 ∧ ψ 0 = 0 ∧
    ∀ u w, table (T u) w = ZMod.stdAddChar (ψ w) * table u (σ w)

lemma Covariant.energy_eq {T : State → State} (h : Covariant T) (u : State) :
    energy (T u) = energy u := by
  obtain ⟨σ,ψ,_,hz,hp,e⟩ := h
  apply Complex.ofReal_injective
  simpa only [hz,hp,table_zero,AddChar.map_zero_eq_one,one_mul] using e u 0

lemma Covariant.purity_eq {T : State → State} (h : Covariant T) (u : State) :
    purity (T u) = purity u := by
  obtain ⟨σ,ψ,hi,_,_,e⟩ := h
  have s (w : Label) : spectrum (T u) w = spectrum u (σ w) := by
    change ‖table (T u) w‖ ^ 2 = ‖table u (σ w)‖ ^ 2
    rw [e,norm_mul,AddChar.norm_apply,one_mul]
  let ρ := Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hi,rfl⟩)
  unfold purity
  simp only [s]
  exact congrArg (· / (3:ℝ)^2) (Equiv.sum_comp ρ (fun w => (spectrum u w)^2))

theorem conjugate_covariant : Covariant conjugate := by
  refine ⟨fun w => (-w.1,w.2), fun w => -dot w.1 w.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩
    simp
  · simp
  · simp [dot]
  · rintro u ⟨a,b⟩
    unfold table amp
    simp only [conjugate, starRingEnd_apply, star_star, mul_sum]
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro x
    simp only [Equiv.coe_addRight, add_neg_cancel_right, ← starRingEnd_apply]
    have h : phase (x+a) b * ZMod.stdAddChar (-dot a b) = phase x b := by
      rw [phase_add3]
      simp [phase, ← AddChar.map_add_eq_mul]
    rw [← h]
    ring

theorem chirp_covariant {P : QP → F} (hp : Quadratic P) : Covariant (chirp P) := by
  choose d hd using hp
  have dz : d 0 = 0 := by
    have h1 := hd 0 (1,0)
    have h2 := hd 0 (0,1)
    apply Prod.ext
    · simpa [eq_comm,dot] using h1
    · simpa [eq_comm,dot] using h2
  refine ⟨fun w => (w.1,d w.1+w.2), fun w => P w.1-P 0, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨c,e⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,h⟩
    exact Prod.ext rfl (add_left_cancel h)
  · simp [dz]
  · simp
  · rintro u ⟨a,b⟩
    unfold table amp
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [chirp, map_mul, char_conj, phase]
    have h : ZMod.stdAddChar (-P x) * ZMod.stdAddChar (P (x+a)) *
              ZMod.stdAddChar (dot x b) =
              ZMod.stdAddChar (P a-P 0) * ZMod.stdAddChar (dot x (d a+b)) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      rw [neg_add_eq_sub, hd]
      simp only [dot,Prod.fst_add,Prod.snd_add]
      ring
    linear_combination (conj (u x) * u (x+a)) * h

lemma dot_ext3 {b c : QP} (e : ∀ a, dot a b = dot a c) : b = c :=
  Prod.ext (by simpa [dot] using e (1,0)) (by simpa [dot] using e (0,1))

lemma dual3 (h : QP → QP) (hb : Function.Bijective h) (ha : ∀ x y, h (x+y) = h x + h y) :
    ∃ d : QP → QP, Function.Injective d ∧ d 0 = 0 ∧ ∀ (b x : QP), dot (h x) (d b) = dot x b := by
  let l (b : QP) : QP := (dot (h (1,0)) b,dot (h (0,1)) b)
  have e (b x : QP) : dot (h x) b = dot x (l b) := by
    have hadd (x y) : dot (h (x+y)) b = dot (h x) b + dot (h y) b := by
      simp only [ha,dot,Prod.fst_add,Prod.snd_add]
      ring
    have h0 : dot (h 0) b = 0 := by simpa using (hadd 0 0).symm
    have hF : ∀ x : F, x = 0 ∨ x = 1 ∨ x = 1+1 := by decide
    have h1 (t : F) : dot (h (t,0)) b = t * dot (h (1,0)) b := by
      rcases hF t with rfl|rfl|rfl
      · simpa using h0
      · simp
      · simpa [add_mul] using hadd (1,0) (1,0)
    have h2 (t : F) : dot (h (0,t)) b = t * dot (h (0,1)) b := by
      rcases hF t with rfl|rfl|rfl
      · simpa using h0
      · simp
      · simpa [add_mul] using hadd (0,1) (0,1)
    have e' := hadd (x.1,0) (0,x.2)
    rw [h1,h2] at e'
    simpa [dot,l] using e'
  have inj : Function.Injective l := by
    intro b c eq
    apply dot_ext3
    intro a
    obtain ⟨x,rfl⟩ := hb.2 a
    rw [e,e,eq]
  let p := Equiv.ofBijective l ((Fintype.bijective_iff_injective_and_card l).2 ⟨inj,rfl⟩)
  refine ⟨p.symm, p.symm.injective, ?_, ?_⟩
  · apply p.injective
    rw [p.apply_symm_apply]
    change _ = l 0
    simp [l,dot,Prod.ext_iff]
  · intro b x
    rw [e, show l (p.symm b) = b from p.apply_symm_apply b]

theorem relabel_covariant {g : QP → QP} (hg : IsAffine g) : Covariant (relabel g) := by
  let h (x : QP) := g x - g 0
  have hb : Function.Bijective h := by
    refine ⟨fun x y hxy => hg.1.1 (sub_left_inj.mp hxy), ?_⟩
    intro y
    obtain ⟨x,hx⟩ := hg.1.2 (y+g 0)
    exact ⟨x,by simp [h,hx]⟩
  have ha (x y) : h (x+y) = h x + h y := by
    simp only [h,hg.2]
    abel
  obtain ⟨d,hi,dz,e⟩ := dual3 h hb ha
  refine ⟨fun w => (h w.1,d w.2), fun w => -dot (g 0) (d w.2), ?_, ?_, ?_, ?_⟩
  · intro w v eq
    exact Prod.ext (hb.1 (congrArg Prod.fst eq)) (hi (congrArg Prod.snd eq))
  · simp [h,dz]
  · simp [dz,dot]
  · rintro u ⟨a,b⟩
    unfold table amp
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.ofBijective g hg.1)
    intro x
    have eq : ZMod.stdAddChar (-dot (g 0) (d b)) * phase (g x) (d b) = phase x b := by
      rw [phase,phase,← AddChar.map_add_eq_mul, ← e b x]
      congr 1
      simp only [h,dot,Prod.fst_sub,Prod.snd_sub]
      ring
    simp only [Equiv.ofBijective_apply,relabel]
    rw [← eq,show g (x+a) = g x + h a by simp [hg.2,h,add_sub_assoc]]
    ring

private def kern (u : State) (a b : QP) (s t j k : F) :=
  conj (ZMod.stdAddChar (t*j) * u (s,j)) *
    (ZMod.stdAddChar ((t+a.2)*k) * u (s+a.1,k)) * phase (s,t) b

private lemma kern_sum (u : State) (a b : QP) (s j k : F) :
    (∑ t, kern u a b s t j k) =
    if k=j-b.2 then
      3 * ZMod.stdAddChar (-(a.2*b.2)) *
        (conj (u (s,j)) * u ((s,j)+(a.1,-b.2)) * phase (s,j) (b.1,a.2))
    else 0 := by
  let c := conj (u (s,j)) * u (s+a.1,k) * ZMod.stdAddChar (a.2*k+s*b.1)
  have eq (t) : kern u a b s t j k = c * ZMod.stdAddChar (t*(k-j+b.2)) := by
    simp only [kern, c, phase, dot, map_mul, char_conj]
    have h : ZMod.stdAddChar (-(t*j)) * ZMod.stdAddChar ((t+a.2)*k) *
        ZMod.stdAddChar (s*b.1+t*b.2) =
        ZMod.stdAddChar (a.2*k+s*b.1) * ZMod.stdAddChar (t*(k-j+b.2)) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination conj (u (s,j)) * u (s+a.1,k) * h
  simp_rw [eq, ← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 3)]
  rw [show k-j+b.2 = k-(j-b.2) by abel]
  simp only [sub_eq_zero]
  split_ifs with hk
  · subst k
    simp only [ZMod.card,Nat.cast_ofNat, c, phase,dot,sub_eq_add_neg]
    rw [show ((s,j) : QP) + (a.1,-b.2) = (s+a.1,j + -b.2) from rfl]
    have h : ZMod.stdAddChar (a.2*(j+ -b.2)+s*b.1) = ZMod.stdAddChar (-(a.2*b.2)) *
        ZMod.stdAddChar (s*b.1+j*a.2) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [h]
    ring
  · simp

private lemma pf_row (u : State) (a b : QP) (s : F) :
    (∑ t, conj (pFourier u (s,t)) * pFourier u ((s,t)+a) * phase (s,t) b) =
    ZMod.stdAddChar (-(a.2*b.2)) *
      ∑ j, conj (u (s,j)) * u ((s,j)+(a.1,-b.2)) * phase (s,j) (b.1,a.2) := by
  have hnorm : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hex (t) :
      conj (pFourier u (s,t)) * pFourier u ((s,t)+a) * phase (s,t) b =
      (3:ℂ)⁻¹ * ∑ j, ∑ k, kern u a b s t j k := by
    simp only [pFourier, map_mul, map_inv₀, Complex.conj_ofReal,Prod.fst_add,Prod.snd_add]
    rw [mul_mul_mul_comm, ← sq, inv_pow, hnorm, mul_assoc]
    simp only [map_sum, kern, sum_mul, mul_sum]
    exact sum_comm
  simp_rw [hex, ← mul_sum]
  rw [sum_comm]
  have swap (j : F) : (∑ t, ∑ k, kern u a b s t j k) = (∑ k, ∑ t, kern u a b s t j k) := sum_comm
  simp_rw [swap, kern_sum]
  simp only [sum_ite_eq', mem_univ, if_true, ← mul_sum]
  ring

theorem pFourier_covariant : Covariant pFourier := by
  refine ⟨fun w => ((w.1.1,-w.2.2),(w.2.1,w.1.2)), fun w => -(w.1.2*w.2.2),
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a,c⟩,⟨b,d⟩⟩ ⟨⟨x,z⟩,⟨y,w⟩⟩
    simp
    tauto
  · simp [Prod.ext_iff]
  · simp
  · rintro u ⟨a,b⟩
    unfold table amp
    simp only [Fintype.sum_prod_type, pf_row, ← mul_sum]

/-- Every entry of a table produced from the input by our operations is
    one of at most 243 phased input expectations. Some other tables may
    also have this property. Requiring realizability, unit norm and the same
    purity makes the enlarged set as useful as the orbit. -/
private def encodeTable (z : State) (c : Label → F × Label) (w : Label) :=
  ZMod.stdAddChar (c w).1 * table z (c w).2

private def Tables (z : State) :=
  {a : Label → ℂ // (∃ u : State, table u = a ∧ energy u = 1 ∧ purity u = purity z) ∧
    ∃ c, encodeTable z c = a}

private def tablesFintype (z : State) : Fintype (Tables z) := by
  classical
  let code (a : Tables z) := Classical.choose a.2.2
  have hk (a : Tables z) : encodeTable z (code a) = a.1 := Classical.choose_spec a.2.2
  apply Fintype.ofInjective code
  intro x y h
  apply Subtype.ext
  rw [← hk x, ← hk y, h]

private def source {z : State} (a : Tables z) : State := Classical.choose a.2.1

private lemma source_spec {z : State} (a : Tables z) :
    table (source a) = a.1 ∧ energy (source a) = 1 ∧ purity (source a) = purity z :=
  Classical.choose_spec a.2.1

private def transport {z : State} (T : State → State) (h : Covariant T) (a : Tables z) :
    Tables z := by
  refine ⟨table (T (source a)), ⟨T (source a),rfl, ?_, ?_⟩, ?_⟩
  · rw [h.energy_eq, (source_spec a).2.1]
  · rw [h.purity_eq, (source_spec a).2.2]
  · obtain ⟨σ,ψ,_,_,_,e⟩ := h
    obtain ⟨c,hc⟩ := a.2.2
    refine ⟨fun w => (ψ w + (c (σ w)).1,(c (σ w)).2), ?_⟩
    funext w
    rw [e, (source_spec a).1, ← hc]
    simp only [encodeTable,AddChar.map_add_eq_mul,mul_assoc]

private lemma transport_inj {z : State} {T : State → State} (h : Covariant T) :
    Function.Injective (transport (z := z) T h) := by
  intro a b eq
  have ht : table (T (source a)) = table (T (source b)) := congrArg Subtype.val eq
  obtain ⟨σ,ψ,hi,_,_,e⟩ := h
  have hb := ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hi,rfl⟩).2
  apply Subtype.ext
  funext v
  obtain ⟨w,rfl⟩ := hb v
  have he := congrFun ht w
  rw [e, e, (source_spec a).1, (source_spec b).1] at he
  exact mul_left_cancel₀ (by
    intro hz
    have hn := AddChar.norm_apply (ZMod.stdAddChar) (ψ w)
    simp [hz] at hn) he

private lemma invariant_sum {z : State} [Fintype (Tables z)]
    {T : State → State} (h : Covariant T) (c : ℂ) (f : State → ℂ) (hf : Balanced f) :
    ∑ a : Tables z, c * f (T (source a)) = ∑ a : Tables z, c * f (source a) := by
  let ρ : Tables z ≃ Tables z := Equiv.ofBijective (transport T h)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨transport_inj h,rfl⟩)
  apply Fintype.sum_equiv ρ
  intro a
  congr 1
  apply hf
  exact table_balanced (source_spec (ρ a)).1.symm

/-- Uniform averaging over the finite set of compatible Weyl tables.
    Representatives are needed only to evaluate the balanced expressions. -/
theorem ensemble_exists (z : State) (hz : energy z = 1) : Nonempty (Ensemble z) := by
  classical
  letI := tablesFintype z
  haveI : Nonempty (Tables z) :=
    ⟨⟨table z, ⟨z,rfl,hz,rfl⟩, ⟨fun w => (0,w), by ext w; simp [encodeTable]⟩⟩⟩
  let p := (Fintype.card (Tables z) : ℝ)⁻¹
  refine ⟨{ Ω := Tables z
            U := source
            μ := fun _ => p
            prob := fun _ => by unfold p; positivity
            tot := ?_
            unit := fun a => (source_spec a).2.1
            inv := fun a => (source_spec a).2.2
            affine := fun _ hg => invariant_sum (relabel_covariant hg) (p : ℂ)
            fourier := invariant_sum pFourier_covariant (p : ℂ)
            quadratic := fun _ hp => invariant_sum (chirp_covariant hp) (p : ℂ)
            conjugation := invariant_sum conjugate_covariant (p : ℂ) }⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

end R3.Magic.Certificate
