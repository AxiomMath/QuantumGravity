import QG.Scalar.Fields.Flight.Optics.FlightRadialCore
import QG.Scalar.Measurements.Stations.Waves.StationWaveProbes

/-! Real quadratures of an annular forcing in the incident frame. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace Interval Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)
open private faceOneBodyOfAmp_inner from QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def FlightWavePair (c : Constants) (T : Tangent) (r : Label → ℂ)
    (U V : QG.Scalar.Laboratory.FaceOneBody) : Prop :=
  ∀ w, 2 * (⟪stationWaveTest c T w,U⟫_ℂ).im = (r w).re ∧
       2 * (⟪stationWaveTest c T w,V⟫_ℂ).im = (r w).im

theorem flight_wave_unique (c : Constants) (T : Tangent) {U V : QG.Scalar.Laboratory.FaceOneBody}
    (h : ∀ w, 2 * (⟪stationWaveTest c T w,U⟫_ℂ).im =
      2 * (⟪stationWaveTest c T w,V⟫_ℂ).im) : U = V := by
  let f := frameRep (V : RealFrameAmbient)
  have hf : Amplitude f := QG.Scalar.Laboratory.faceOneBodyBand_valid V
  have hg := mapValid T.continuous.2 hf
  have he : V = QG.Scalar.Laboratory.faceOneBodyOfAmp (T.direct (T.inverse f)) (mapValid T.continuous.1 hg) := by
    apply Subtype.ext
    exact (QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep V).symm.trans
      (ampLp_congr hf (mapValid T.continuous.1 hg) (T.onto _ hf).1.symm)
  refine Eq.trans (stationWaveTest_separates c T hg U ?_) he.symm
  intro w
  rw [h w,he]
  rw [stationWaveTest,faceOneBodyOfAmp_inner,
    T.symplectic _ _ (amplitude_valid c.quantum w) hg]

end QG.Scalar.Fields
