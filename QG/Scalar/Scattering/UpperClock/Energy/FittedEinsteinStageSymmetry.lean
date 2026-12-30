import QG.Scalar.Scattering.DatedPackets.FittedCubicRotation
import QG.Scalar.Scattering.UpperClock.Energy.FittedStationaryRotation
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinForm
import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorPolarization
import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorColumnSymmetry

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.CellRegion Canonical.BH.RegularFlow
open FittedTaylorWickSymmetry FittedStationaryRotation

/-- The installed Taylor terms satisfy all three signed-tail laws. -/
theorem trialOrderedEinsteinTerms_stageTailLaws (c : Constants) (F : Profiles)
    (j : ℕ) {q : ℝ} (hq : 1 ≤ q) (L : ℝ) :
    StageTailLaws (c := c) F j hq L (trialOrderedEinsteinTerms c j) :=
  stageTailLaws_of_formLaws F j hq L _ (fun p hp =>
    p.polarization_formLaws
      (trialOrderedEinsteinTerms_formLaws c j (fittedEinsteinCubicRotation c)
        (stationaryEnergy_rotation_supplier c) p hp))

/-- Both Wick copies and their weighted Grams satisfy the fitted map's stage inputs. -/
theorem trialOrderedEinsteinTerms_stageInputs {c : Constants} (x : Realized c) (F : Profiles)
    (j : ℕ) (hj : 3 ≤ j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbj : b ≤ (j : ℝ)^18) (L : ℝ) (hL : 0 < L) :
    FittedOrderedSymmetry.StageInputs x F j hj ha hb hbj L hL (trialOrderedEinsteinTerms c j) :=
  stageInputs_of_tailLaws x F j hj ha L hL hb hbj _ (fun hq _ =>
    trialOrderedEinsteinTerms_stageTailLaws c F j hq L)

end QG.Scalar.Scattering
