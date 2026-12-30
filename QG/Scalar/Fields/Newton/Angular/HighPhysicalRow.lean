import QG.Scalar.Fields.Newton.Angular.HighAngularSymbol
import QG.Scalar.Fields.Newton.Readings.HighPhaseGate
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge

/-! The normalized two-edge polynomial and the two parts of the
physical interaction on the energy space of order two. -/

noncomputable section

open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

variable {c : Constants} {M : UpperMesh} (d : Design c M) (F : Profiles)
    (a : ℝ) (i : ℕ) {L : ℝ} (hL : 0 < L)
    (hj : 3 ≤ d.windows.stage (scale i)) {b ℓ : ℝ}
    (hb : 0 < b) (hbj : b ≤ (d.windows.stage (scale i):ℝ)^18)
    (hℓ : 0 < ℓ) (p H : ℝ[X])

/-- The sine in the signed correction comes from the lower of the
two edges. All readings have the same laboratory scale. -/
def highPhysicalPair (x : E) : ℝ :=
  let j := d.windows.stage (scale i)
  let hr : 0 < scale i := by unfold scale; positivity
  let hh : 1 ≤ trialOrderedHeight b := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  let z (q : ℝ) := newtonOrderedPoint (fun k => highPhaseOrdered c F j q hr hL hh k x)
  let w := newtonPhysicalEdge c a hj hb hbj hℓ (newtonPhaseDilation (div_pos hL hr) x)
  let copy (q : ℝ) := newtonOrderedCopyValue c a j b p H (z q) (w q)
  copy 1 + 1/7 * trialOrderedSineSymbol a (z 1)^2 * (copy 1 - copy 2)

/-- The ordinary interaction, before restoring the sharp angular transition. -/
def highOrdinaryRow (x : E) : ℝ :=
  let m := movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree x)
  let mask := highSoftMask a (fun k => highPhaseActivation d F i hL k.succ x)
  m^2 * (scale i / L * mask * highPhysicalPair d F a i hL hj hb hbj hℓ p H x)

/-- The angular remainder before multiplication by the mass profile
and the explicit signed prefactor. -/
def highAngularRow (x : E) : ℝ :=
  let hr : 0 < scale i := by unfold scale; positivity
  let w := newtonPhysicalEdge c a hj hb hbj hℓ (newtonPhaseDilation (div_pos hL hr) x)
  highAngularTerm a (F.epsilon (d.windows.stage (scale i)))
    (fun k => highPhaseActivation d F i hL k x) (p.eval (w 1).1)

/-- The full interaction, with the exterior on both sides of the
same physical two-edge polynomial. -/
def highPhysicalRow (x : E) : ℝ :=
  let m := movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree x)
  let guard := newtonGuardSymbol a (F.epsilon (d.windows.stage (scale i)))
    (fun k => highPhaseActivation d F i hL k x)
  m^2 * (scale i / L * guard^2 * highPhysicalPair d F a i hL hj hb hbj hℓ p H x)

end QG.Scalar.Fields
