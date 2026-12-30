import QG.Scalar.Fields.Newton.Activation.HighJetBasic
import QG.Scalar.Fields.Newton.Activation.HighSelectedExterior
import QG.Scalar.Fields.Newton.Activation.HighStrongExterior
import QG.Scalar.Fields.Newton.Activation.NewtonExteriorValue
import QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial

/-! The selected strong exterior with its classical Gram value. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation
open Canonical.CellRegion (scale)
open Canonical.RadialDelay (Design UpperMesh)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amplitude_real_smul from QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- On the selected shell, the jet of the strong exterior has the classical
Gram value at the centre and along each weighted amplitude line. -/
theorem high_profile_strong {c : Constants} {M : UpperMesh}
    (d : Design c M) {x : Realized c} {a : ℝ} {m : ℕ}
    (A : Canonical.CellRegion.Data x d.windows a m)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) d.windows first)
    (hRate : ∀ᶠ j in atTop, highStageRate old (highProfileExteriorCost c a A.profiles) j ≤ |rate j|)
    {I : Set ℝ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp}
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale d.windows (L n) (i n))
    (hI : IsCompact I)
    (hCurve : HighShellCurve c d.windows a I L (fun n => scale (i n)) y)
    (hFloor : ∀ᶠ n in atTop, ∀ s ∈ I, L n ^ (99/100 : ℝ) / 4 ≤ L n * xNorm 0 (y n s) ^ 2)
    (hInterval : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ,
      (∀ᶠ n in atTop, s n ∈ I) →
      BroadIntervals c d.windows (L ∘ φ) (fun n => y (φ n) (s n))) :
    HighJet c I L y
      (fun n => highStrongExterior d A.profiles
        a A.carrierStart (i n))
      (fun n f => newtonGramValue d A f (L n) (i n)) := by
  obtain ⟨B, Q, hVar, hSecond, hRead⟩ := high_profile_exterior d A.a_pos A.profiles windows hRate hL hNear hI hCurve
  have hStrong := high_strong_exterior d A.profiles A.a_pos
    A.carrierStart hL hFloor hInterval hRead
  refine HighJet.congr_lines (B := B) (D := Q) hStrong hVar hSecond
    (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [hL.eventually_gt_atTop 0, hCurve.date] with n hl hn
  have hValue {g : Amp} (hg : Amplitude g) (hgW : Amplitude (weightAmp (labelWeight 1) g)) :
      highExteriorReadSymbol c a (A.profiles.epsilon (d.windows.stage (scale (i n))))
        (fun q => newtonReading g (L n) (scale (i n))
          (highExteriorReadLeg d A.profiles (i n) q)) =
        newtonGramValue d A g (L n) (i n) := by
    unfold newtonGramValue
    exact high_exterior_read_value d A.profiles A.a_pos (i n) hl hg hgW
  intro s _
  have hf := (hn.smooth s).2
  have hfW := hn.weighted s 1
  refine ⟨hValue hf hfW, ?_⟩
  intro v hv hvW r
  refine hValue (amplitude_add hf (amplitude_real_smul r hv)) ?_
  rw [weighted_amp_add, weightAmp_real_smul]
  exact amplitude_add hfW (amplitude_real_smul r (hvW 1))

/-- The original selected strong exterior with its trial-profile cost. -/
theorem high_selected_strong {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highStageRate old (highExteriorCost c S.blocks.a) j ≤ |rate j|)
    {I : Set ℝ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp}
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    (hI : IsCompact I)
    (hCurve : HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y)
    (hFloor : ∀ᶠ n in atTop, ∀ s ∈ I, L n ^ (99/100 : ℝ) / 4 ≤ L n * xNorm 0 (y n s) ^ 2)
    (hInterval : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ,
      (∀ᶠ n in atTop, s n ∈ I) →
      BroadIntervals c S.design.windows (L ∘ φ) (fun n => y (φ n) (s n))) :
    HighJet c I L y
      (fun n => highStrongExterior S.design S.fit.region.profiles
        S.blocks.a S.fit.region.carrierStart (i n))
      (fun n f => newtonGramValue S.design S.fit.region f (L n) (i n)) :=
  high_profile_strong S.design S.fit.region windows (by
    rw [trial.stages.profiles]
    exact hRate) hL hNear hI hCurve hFloor hInterval

end QG.Scalar.Fields
