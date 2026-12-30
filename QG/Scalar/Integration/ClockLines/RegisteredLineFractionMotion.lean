import QG.Scalar.Integration.Placement.RegisteredClockPartition
import QG.Scalar.Scattering.Radial.RadialMotionCore

/-! The unfolded fraction spectrum on the compression before the
clock puts. Only the active count-windowed terms enter its events. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Scattering (RadialMotion)
open Scattering.FittedRoundedSymmetry (boundedSpectrum_commutes_real)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
    (d : Canonical.BH.Compression x J s)

/-- Both unitary and antiunitary motions preserve the unfolded real
resolution, also at masses in the low transition. -/
theorem lineFraction_motion (M : RadialMotion)
    (terms : ∀ i ≥ s.floor, Function.Commute (d.Z i) (M.act x))
    (b : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    Function.Commute ((lineFractionSpectrum d b).P E) (M.act x) := by
  have hT : Function.Commute (lineFractionOperator d b) (M.realAction x) := by
    intro u
    simp only [lineFractionOperator, sum_apply, smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : s.floor ≤ i
    · simp only [M.realAction_apply, terms i hi u]
    · simp [s.inactive.1 i (lt_of_not_ge hi)]
  intro u
  simpa only [lineFractionSpectrum, M.realAction_apply] using
    boundedSpectrum_commutes_real (M.realAction x) _ (lineFractionOperator_selfAdjoint d b) hT hE u

end QG.Scalar.Integration.RegisteredClockBlocks
