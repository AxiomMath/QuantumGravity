import QG.Scalar.Measurements.Stations.Recovery.StationFrameCorrect
import QG.Scalar.Measurements.Stations.Pulses.StationSkewCorrectAxes
import QG.Boson.AmpSpace

/-! Skew correction of an ordinary amplitude list within one complex subspace. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Canonical.StationFlags Canonical.StationSources

set_option autoImplicit false

/-- The real skew correction preserves the complex subspace of the projected
columns and controls the ordinary Lebesgue L² error on every axis. -/
theorem stationBandCorrect {ι : Type} [Fintype ι]
    (V : Submodule ℂ RealFrameAmbient) (ideal raw : AxisIndex ι → Amp)
    {M η ε : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hε : 0 < ε)
    (hShift : Shift (fun i => ideal (i,false)) (fun i => ideal (i,true)))
    (hNorm : ∀ i, normAmp (ideal i) ≤ M)
    (hRaw : ∀ i, Amplitude (raw i) ∧ ampLp (raw i) ∈ V ∧ normAmp (raw i - ideal i) ≤ η)
    (hSmall : StationFrameCorrectionBounds ι M η ε) :
    ∃ f : AxisIndex ι → Amp, Shift (fun i => f (i,false)) (fun i => f (i,true)) ∧
      ∀ i, ampLp (f i) ∈ V ∧ normAmp (f i - ideal i) ≤ ε := by
  have hWeight (a : Amp) : weightedAmp a (fun p => Real.sqrt (0 * 1 * ‖p‖)) = 0 := by
    funext p
    simp [weightedAmp]
  have hEnergy (i : AxisIndex ι) :
      Amplitude (weightedAmp (ideal i) (fun p => Real.sqrt (0 * 1 * ‖p‖))) ∧
        normAmp (weightedAmp (ideal i) (fun p => Real.sqrt (0 * 1 * ‖p‖))) ≤ M := by
    rw [hWeight, normAmp_zero]
    exact ⟨zero_amplitude, hM⟩
  have hData (i : AxisIndex ι) : axisError 0 1 η (raw i) (ideal i) := by
    simp only [axisError, hWeight, normAmp_zero]
    exact ⟨amplitude_sub (hRaw i).1 (stationAxis_valid hShift i), (hRaw i).2.2,
      zero_amplitude, hη⟩
  obtain ⟨f, ⟨_, hErrors, B, _, _, hB⟩, hf⟩ :=
    stationSources_corrected_of_axisError ideal raw hM hη hε hShift hNorm hEnergy hData
      hSmall.1 hSmall.2.1 hSmall.2.2
  refine ⟨f, hf, fun i => ?_⟩
  have hError : axisError 0 1 ε (f i) (ideal i) := (hErrors i).2.2.2
  refine ⟨?_, hError.2.1⟩
  obtain ⟨hValid, hSum⟩ := stationAxis_sum raw (fun j => (hRaw j).1) (fun j => B j i)
  rw [ampLp_congr (stationAxis_valid hf i) hValid (hB i), hSum]
  exact V.sum_mem fun j _ => V.smul_mem _ (hRaw j).2.1

end QG.Scalar.Measurements.Stations
