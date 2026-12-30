import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLabel
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClock
import QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor

/-! Free flight on the weighted Taylor data of a moving label. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private flight_add from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private freeFlight_real_smul from QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private softEnergy_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergyJoin

set_option autoImplicit false

/-- Free flight transports every weighted Taylor coefficient and preserves the remainder bounds. -/
theorem ScaleLabelJet.flight {L : ℕ → ℝ} {p : ℕ → ℝ → Amp} {c : Constants}
    (hp : ScaleLabelJet L (fun n t => toAmp c (p n t))) (T : ℝ) :
    ScaleLabelJet L (fun n t => toAmp c (freeFlight T (p n t))) := by
  have hComm (a : Amp) : toAmp c (freeFlight T a) = freeFlight T (toAmp c a) :=
    softEnergy_weight_flight T a _
  have hValid {a : Amp} (ha : Amplitude a ∧ ∀ j, Amplitude (weightAmp (labelWeight j) a)) :
      Amplitude (freeFlight T a) ∧ ∀ j, Amplitude (weightAmp (labelWeight j) (freeFlight T a)) := by
    refine ⟨freeFlight_valid T ha.1, fun j => ?_⟩
    rw [softBall_weight_flight]
    exact freeFlight_valid T (ha.2 j)
  have hNorm (j : ℕ) (a : Amp) :
      normAmp (weightAmp (labelWeight j) (freeFlight T a)) = normAmp (weightAmp (labelWeight j) a) := by
    rw [softBall_weight_flight, normAmp_flight]
  have hScale {f : ℕ → Amp} (hf : ScaleLabel L f) :
      ScaleLabel L (fun n => freeFlight T (f n)) := by
    refine ⟨hf.valid.mono (fun _ => hValid), fun j ε hε => ?_⟩
    exact (hf.size j ε hε).mono fun n hn => (hNorm j (f n)).trans_le hn
  simp only [hComm]
  obtain ⟨hBase, d, e, r, hd, he, hr⟩ := hp
  refine ⟨hScale hBase, fun n => freeFlight T (d n), fun n => freeFlight T (e n),
    fun n t => freeFlight T (r n t), hScale hd, hScale he, ?_⟩
  filter_upwards [hr] with n hn
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [hn.1] with t ht
    obtain ⟨ha, hw⟩ := hValid ⟨ht.1, ht.2.1⟩
    refine ⟨ha, hw, ?_⟩
    simpa only [flight_add, freeFlight_real_smul] using flight_congr T ht.2.2
  · obtain ⟨C, hC, hB⟩ := hn.2 j
    exact ⟨C, hC, hB.mono fun t ht => (hNorm j (r n t)).trans_le ht⟩

end QG.Scalar.Fields
