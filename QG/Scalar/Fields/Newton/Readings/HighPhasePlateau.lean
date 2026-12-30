import QG.Scalar.Fields.Newton.Readings.HighPhaseLegs
import QG.Scalar.Fields.Newton.Readings.HighLambdaFloor
import QG.Scalar.Fields.Newton.Readings.HighReserveFloor
import QG.Scalar.Fields.Transfers.MovingOrderedWaitStrongGuard
import QG.Scalar.Fields.Newton.Activation.NewtonStrongReading
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

/-! Plateau and scale bounds for the strong phase readings. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Canonical.BH.RegularFlow (coordinates)
open Canonical.CellRegion (Profiles scale)
open Canonical.RadialDelay (Design UpperMesh)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

/-- A uniform strong radius puts the strong guard on its plateau wherever
the mass profile is active. The two reading thresholds bound the laboratory
scale by the squared stage and height, respectively. -/
theorem high_phase_plateau (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ ρ > (0 : ℝ), ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ)
      (hj : 3 ≤ d.windows.stage (scale i)) {L : ℝ} (hL : 0 < L) (z : E), ‖z‖ ≤ ρ →
      (movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree z) ≠ 0 →
        movingOrderedWait_strongProfile (highPhaseActivation d F i hL 0 z / a) = 1) ∧
      (a / 8 ≤ highPhaseActivation d F i hL 1 z →
        L / scale i ≤ (4 * c.length ^ 2 / c.mass / (a / 8)) * (d.windows.stage (scale i) : ℝ) ^ 2) ∧
      ∀ (q : ℝ) {h : ℝ} (hh : 1 ≤ h),
        a / 8 ≤ highPhaseOrdered c F (d.windows.stage (scale i)) q
          (show 0 < scale i by unfold scale; positivity) hL hh 4 z →
        L / scale i ≤ (4 * c.length ^ 2 / c.mass / (a / 8)) * h ^ 2 := by
  let R := Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2))
  let D := Real.sqrt (Fintype.card Component)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hD : 0 < D := Real.sqrt_pos.mpr (by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Component))
  refine ⟨min 1 R / D, div_pos (lt_min zero_lt_one hR) hD, ?_⟩
  intro M d F i hj L hL z hz
  have hr : 0 < scale i := by unfold scale; positivity
  let j := d.windows.stage (scale i)
  let ζ := trialOrderedExteriorTaper d.windows i
  obtain ⟨y, hy, hCoords⟩ := freeSpace_realize z.property
  let f := toAmp c y
  have hAE : toEnergy c f =ᵐ[volume] y := toEnergy_toAmp c y
  have hf : X 2 (toEnergy c f) := X_ae hy hAE.symm
  have hPoint : trialStrongPoint hf = z := Subtype.ext
    ((Canonical.SmallBranch.coordinates_congr hf hy hAE).trans hCoords)
  have hEnergy : strongFree z = normAmp (toEnergy c f) ^ 2 := by
    rw [← hPoint, strongFree_weakNorm, weakNorm_physical hf]
  have hSize : xNorm 2 (toEnergy c f) ≤ min 1 R := calc
    _ ≤ D * ‖trialStrongPoint hf‖ := xNorm_le_coordinates hf
    _ = D * ‖z‖ := by rw [hPoint]
    _ ≤ _ := (le_div_iff₀' hD).mp hz
  have hSize₁ : xNorm 1 (toEnergy c f) ≤ 1 :=
    (lower_X (by decide : 1 ≤ 2) hf).2.trans (hSize.trans (min_le_left _ _))
  have hActivation (p : Fin 7) : highPhaseActivation d F i hL p z =
      newtonReading f L (scale i) (newtonActivationLeg c F j (scale i) ζ p) := by
    rw [← hPoint]
    exact (high_phase_activation d F i hj hL p).2.2.2 hf
  refine ⟨?_, ?_, ?_⟩
  · intro hMass
    rw [hEnergy] at hMass
    have hζ (w : ℝ) : |ζ w| ≤ 1 := by
      have hw := trialPrimeTheta_range j w
      exact (abs_of_nonneg hw.1).trans_le hw.2
    apply movingOrderedWait_strongProfile_low
    rw [hActivation 0]
    exact (div_le_iff₀ ha).mpr
      (newton_strong_reading ha hL hr hf (hSize.trans (min_le_right _ _)) hMass F j hζ)
  · intro hReading
    rw [hActivation 1] at hReading
    exact high_lambda_floor ha F hj hL hr ζ hf hSize₁ hReading
  · intro q h hh hReading
    have hOrdered : highPhaseOrdered c F j q hr hL hh 4 z =
        newtonReading f L (scale i) (newtonOrderedLeg c F j q (scale i) h 4) := by
      rw [← hPoint]
      exact (high_phase_ordered c F hj q hr hL hh 4).2.2.2 hf
    exact high_reserve_floor ha F q hh hL hr hf hSize₁ (hReading.trans_eq hOrdered)

end QG.Scalar.Fields
