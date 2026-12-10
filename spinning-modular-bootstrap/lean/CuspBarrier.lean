import SliceBarrier
import CuspLoss

namespace ModularTwelve
open Real Set MeasureTheory
open scoped ENNReal

/-- Uniform Jensen obstruction for the nontrivial denominators. Its radius loss has
a fixed positive coefficient even as the radius approaches the critical slit. -/
theorem arithmetic_slice_barrier {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip,g (-z)=g z) (hM : ∀ z ∈ unitStrip,‖g z‖≤1)
    {A q r m P N : ℝ} (hA : 0≤A) (hq : 2≤q) (hm : 0≤m) (hmr : m≤r)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit) (hP : 0≤P) (hN : 0≤N)
    (hpeak : logLoss (g m) ≤ ENNReal.ofReal (2*(A/q)*m+P))
    (hmass : (∫⁻ x in Ioi (r+(criticalSlit-r)/4),
      ENNReal.ofReal (‖g (x:ℂ)‖*exp (2*A*x))) ≤ ENNReal.ofReal N) :
    (A/q)*r ≤ P+log (1+N/((criticalSlit-r)/4))+1 := by
  let l := (criticalSlit-r)/4
  let a := A/q
  let T := 1+N/l
  have hl : 0<l := div_pos (sub_pos.mpr hr1) (by norm_num)
  have qp : 0<q := by linarith
  have ap : 0≤a := div_nonneg hA qp.le
  have rp : 0≤r := by linarith [critical_slit_value.1]
  have hT : 1≤T := le_add_of_nonneg_right (div_nonneg hN hl.le)
  have aeq : a*q=A := div_mul_cancel₀ _ qp.ne'
  have M := strip_moment_barrier ha he hM hA hm hmr hr1 (show 0≤2*(A/q)*m+P by positivity) hN hT hpeak
    (show 0≤a*(2*m+r) by positivity) (fun s hs => by
      have hsm : m<s := by linarith only [hs.1,hmr,hl,show l=(criticalSlit-r)/4 from rfl]
      have hs1 : s≤criticalSlit := by linarith only [hs.2,hr1]
      have hrs : r≤s := by linarith only [hs.1,hl,show l=(criticalSlit-r)/4 from rfl]
      have loss := arithmetic_physical_loss hm hsm hs1 hq
      unfold slitPotential at loss
      have L := mul_le_mul_of_nonneg_left
        (show 2*m+r≤(2*q)*(∫ x in Ioi s,x*slitKernel m s x) by linarith only [loss,hrs]) ap
      nlinarith only [L,congrArg (fun y : ℝ => y*(∫ x in Ioi s,x*slitKernel m s x)) aeq]) hmass
  have hlT : 0<T*l := mul_pos (zero_lt_one.trans_le hT) hl
  have n1 : N/(T*l)≤1 := (div_le_one hlT).2 (by dsimp [T]; rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul]; linarith)
  change a*(2*m+r) ≤ (2*a*m+P)+log T+N/(T*l) at M
  change a*r≤P+log T+1
  linarith only [M,n1,show a*(2*m+r)=2*a*m+a*r by ring]

end ModularTwelve
