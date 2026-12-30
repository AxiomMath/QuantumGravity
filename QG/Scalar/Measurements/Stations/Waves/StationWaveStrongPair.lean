import QG.Scalar.Measurements.Stations.Waves.StationWaveStrongWeight
import QG.Scalar.Measurements.Stations.Waves.StationWaveStrongUndo
import QG.Scalar.Measurements.Stations.Waves.StationWaveStrongLabels
import QG.Scalar.Fields.Reconstruction.RankTests

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Fields QG.Scalar.Geometry Filter
open scoped Topology

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp

open private annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

/-- Approximate each restored input by annular labels in amplitude and weighted energy. -/
theorem stationWaveStrongPair (c : Constants) {b K M : ℝ} (hb : 0 < b)
    {A : FrameOp} {q : List Factor} (hA : FlightFrameFactor b M (A,A))
    (hAA : flightFramePart (A,A) = A) (hq : ∀ d ∈ q, FlightFrameFactor b K d)
    {z : Amp} (hz : Annular z) :
    let y := amplitudePoint hz.1
    ∀ u ∈ ({y, Complex.I • y} : Set amplitudeSpace),
      ∃ f : Amp, ∃ hf : Amplitude f, X 8 f ∧
        amplitudePoint hf = stationWaveUndo A q u ∧
        ∃ w : ℕ → Label, (∀ n, Annular (amplitude c.hbar (w n))) ∧
          Tendsto (fun n => amplitudePoint (amplitude_valid c.quantum (w n))) atTop
            (𝓝 (stationWaveUndo A q u)) ∧
          Tendsto (fun n => xNorm 7 (energyData c (w n) - toEnergy c f)) atTop (𝓝 0) := by
  dsimp only
  intro u hu
  have hSource : ∃ g : Amp, ∃ hg : Annular g, amplitudePoint hg.1 = u := by
    rcases Set.mem_insert_iff.mp hu with h | h
    · exact ⟨z, hz, h.symm⟩
    · exact ⟨Complex.I • z, annular_const_smul Complex.I hz,
        (frame_point_smul Complex.I hz.1).trans (Set.mem_singleton_iff.mp h).symm⟩
  obtain ⟨g, hg, hPoint⟩ := hSource
  have hWeight := (stationWaveStrongWeight hb g).mp (xWeight_annular_amp hg 8)
  obtain ⟨f, hf, hUndo, hfWeight⟩ := stationWaveStrongUndo hA hAA hq hg.1 hWeight
  rw [hPoint] at hUndo
  have hf8 := (stationWaveStrongWeight hb f).mpr hfWeight
  refine ⟨f, hf, hf8, hUndo, ?_⟩
  rw [← hUndo]
  exact stationWaveStrongLabels c hf hf8

end QG.Scalar.Measurements.Stations
