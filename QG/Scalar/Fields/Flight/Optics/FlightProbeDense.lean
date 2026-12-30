import QG.Scalar.Measurements.Stations.Waves.StationWaveTest

/-! Density of the transported physical label probes in the screened one-body space. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid mapSub normCongr)

set_option autoImplicit false

theorem flight_probe_dense (c : Constants) (T : Tangent) :
    DenseRange (stationWaveTest c T) := by
  apply Metric.denseRange_iff.mpr
  intro v ε hε
  let g := frameRep (v : RealFrameAmbient)
  have hg : Amplitude g := QG.Scalar.Laboratory.faceOneBodyBand_valid v
  let f := T.inverse g
  have hf : Amplitude f := mapValid T.continuous.2 hg
  obtain ⟨B, hB⟩ := T.continuous.1
  have hK : 0 < max B 1 := zero_lt_one.trans_le (le_max_right B 1)
  obtain ⟨w, hw⟩ := label_dense c.quantum hf (div_pos hε hK)
  let a := amplitude c.hbar w
  have ha : Amplitude a := amplitude_valid c.quantum w
  have hSubtract : T.direct (a - f) =ᵐ[volume] T.direct a - g :=
    (mapSub T.continuous.1 ha hf).trans (EventuallyEq.rfl.sub (T.onto g hg).1)
  refine ⟨w, ?_⟩
  rw [dist_comm, dist_eq_norm]
  change ‖ampLp (T.direct a) - (v : RealFrameAmbient)‖ < ε
  rw [← QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep v, ← ampLp_sub (mapValid T.continuous.1 ha) hg,
    ampLp_norm (amplitude_sub (mapValid T.continuous.1 ha) hg), ← normCongr hSubtract]
  calc
    normAmp (T.direct (a - f)) ≤ B * normAmp (a - f) := (hB _ (amplitude_sub ha hf)).2.1
    _ ≤ max B 1 * normAmp (a - f) :=
      mul_le_mul_of_nonneg_right (le_max_left B 1) (Real.sqrt_nonneg _)
    _ < max B 1 * (ε / max B 1) := mul_lt_mul_of_pos_left hw hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

end QG.Scalar.Fields
