module
public import KerrNewmanAdSMOTS.Core
public import KerrNewmanAdSMOTS.Stability
public import KerrNewmanAdSMOTS.Reduction
public import KerrNewmanAdSMOTS.NullVariation
public import KerrNewmanAdSMOTS.TimeSymmetric
public import KerrNewmanAdSMOTS.HorizonFrame
public import KerrNewmanAdSMOTS.MeridianHorizon
public import KerrNewmanAdSMOTS.AxialSphere
public import KerrNewmanAdSMOTS.HorizonDeformation
public import KerrNewmanAdSMOTS.RotationAtlas
public import KerrNewmanAdSMOTS.EmbeddedBound
public import KerrNewmanAdSMOTS.ActionStabilizer
public import KerrNewmanAdSMOTS.ActionMetric
public import KerrNewmanAdSMOTS.OrbitInterval
public import KerrNewmanAdSMOTS.Hennig

/-!
# Kerr–Newman–(A)dS area–angular momentum–charge inequality: Lean development

* `KerrNewmanAdSMOTS.Core`: the reduced inequality, the charge bound, and the rigidity
  Wronskian, from the symmetrized stability inequality (an explicit hypothesis).
* `KerrNewmanAdSMOTS.Stability`: the split of the stability operator into its past-null part
  and the direction-weighted shear term; equality forces the weighted term to vanish.
* `KerrNewmanAdSMOTS.Reduction`: the reduced stability operator; the symmetrized stability
  inequality derived from a positive supersolution; the charge bound and the main inequality
  with the supersolution, not the stability inequality, as hypothesis.
* `KerrNewmanAdSMOTS.NullVariation`: jet computation showing that the past-null first
  variation of the outgoing expansion does not contain the shear.
* `KerrNewmanAdSMOTS.TimeSymmetric`: algebra and stability forms of the time-symmetric
  counterexample to the shear clause under past-null stability.
* `KerrNewmanAdSMOTS.HorizonFrame` and `Meridian`: the inequality from compatible horizon charts,
  including the intrinsic coordinate reduction, null-frame Maxwell stress and area coordinate.
* `KerrNewmanAdSMOTS.SurfaceFlux`: the intrinsic inequality with area, spin and charges evaluated in the two-disk sphere atlas.
* `KerrNewmanAdSMOTS.EmbeddedBound`: the inequality from stable embedded cuts in a supplied global axial atlas.
* `KerrNewmanAdSMOTS.ActionPoles` and `ActionStabilizer`: fixed points and local structure of smooth area-preserving actions.
* `KerrNewmanAdSMOTS.SphereDiffeomorphism` constructs the smooth equivariant area coordinate on the original sphere.
* `KerrNewmanAdSMOTS.NativeBound` constructs the adapted metric, normal one-form and scalars and applies the spacetime inequality to compatible embedded deformations.
* `KerrNewmanAdSMOTS.Hennig` derives the horizon and charge bounds from chartwise Einstein–Maxwell data and geometric past-null stability.
* `KerrNewmanAdSMOTS.Audit`: `#print axioms` for every theorem and lemma above.
-/
