import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

/-! Separation in the geometric frame by the original physical labels. -/

open Filter MeasureTheory QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (mapValid)
open private faceOneBodyOfAmp_inner from QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

set_option autoImplicit false

/-- Both entries of the physical pairing use the same real symplectic
change of frame at the equator, before complexifying the source. -/
noncomputable def stationWaveTest (c : Constants) (T : Tangent) (w : Label) : QG.Scalar.Laboratory.FaceOneBody :=
  QG.Scalar.Laboratory.faceOneBodyOfAmp (T.direct (amplitude c.hbar w))
    (mapValid T.continuous.1 (amplitude_valid c.quantum w))

/-- The imaginary readings of the geometric vector determine its preimage
against every unrestricted label. -/
theorem stationWaveTest_separates (c : Constants) (T : Tangent)
    {f : Amp} (hf : Amplitude f) (v : QG.Scalar.Laboratory.FaceOneBody)
    (h : ∀ w : Label, 2 * (⟪stationWaveTest c T w, v⟫_ℂ).im =
      2 * (pairAmp (amplitude c.hbar w) f).im) :
    v = QG.Scalar.Laboratory.faceOneBodyOfAmp (T.direct f) (mapValid T.continuous.1 hf) := by
  let g := T.inverse (frameRep (v : RealFrameAmbient))
  have hv := QG.Scalar.Laboratory.faceOneBodyBand_valid v
  have hg : Amplitude g := mapValid T.continuous.2 hv
  have hImage : v = QG.Scalar.Laboratory.faceOneBodyOfAmp (T.direct g) (mapValid T.continuous.1 hg) := by
    apply Subtype.ext
    exact (QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep v).symm.trans
      (ampLp_congr hv (mapValid T.continuous.1 hg) (T.onto _ hv).1.symm)
  have he := Fields.label_separates c hg hf (fun w => by
    have hw := mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (h w)
    rw [hImage, stationWaveTest, faceOneBodyOfAmp_inner,
      T.symplectic _ _ (amplitude_valid c.quantum w) hg] at hw
    exact hw)
  refine hImage.trans (Subtype.ext ?_)
  exact ampLp_congr (mapValid T.continuous.1 hg) (mapValid T.continuous.1 hf)
    (Geometry.boundedReal_congr T.continuous.1 hg hf he)

end QG.Scalar.Measurements.Stations
