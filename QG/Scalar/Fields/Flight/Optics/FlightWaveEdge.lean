import QG.Scalar.Measurements.Stations.Waves.StationWaveFinite
import QG.Scalar.Measurements.Stations.Waves.StationWaveTest
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

/-! A single Dirichlet edge in the incident frame. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)
open private faceOneBodyOfAmp_inner from QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def flightWaveEdge {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {q C : ℝ} {z : Label} {D : Canonical.Null.Diamond e q z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C) (T : Tangent) (m : ModeIndex)
    {f : ℝ → ℝ} (hf : StationWaveEdge D.B f) : QG.Scalar.Laboratory.FaceOneBody :=
  QG.Scalar.Laboratory.faceOneBodyOfAmp (T.direct (V.f (stationWaveSingle m D.B f)))
    (mapValid T.continuous.1
      (V.norm _ (hf.single D.regular.2.2.2.2.2.2.1 m).1).1)

theorem flight_wave_edge {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {q C : ℝ} {z : Label} {D : Canonical.Null.Diamond e q z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C) (T : Tangent) :
    ∃ M ≥ (0:ℝ), ∀ (m : ModeIndex) {f : ℝ → ℝ} (hf : StationWaveEdge D.B f),
      ‖flightWaveEdge V T m hf‖ ≤ M * halfNorm (stationWaveSingle m D.B f) ∧
      ∀ p : Label, 2 * (⟪stationWaveTest c T p,flightWaveEdge V T m hf⟫_ℂ).im =
        2 * (pairAmp (amplitude c.hbar p) (V.f (stationWaveSingle m D.B f))).im := by
  obtain ⟨K, hK⟩ := T.continuous.1
  refine ⟨|K| * |C|, mul_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  intro m f hf
  let F := stationWaveSingle m D.B f
  have hF := V.norm F (hf.single D.regular.2.2.2.2.2.2.1 m).1
  have hIncident := hK (V.f F) hF.1
  refine ⟨?_, ?_⟩
  · change ‖ampLp (T.direct (V.f F))‖ ≤ (|K| * |C|) * halfNorm F
    have hNorm : 0 ≤ normAmp (V.f F) := by
      rw [← ampLp_norm hF.1]
      exact norm_nonneg _
    have hHalf : 0 ≤ halfNorm F := Real.sqrt_nonneg _
    calc
      _ = normAmp (T.direct (V.f F)) := ampLp_norm hIncident.1
      _ ≤ K * normAmp (V.f F) := hIncident.2.1
      _ ≤ |K| * normAmp (V.f F) := mul_le_mul_of_nonneg_right (le_abs_self _) hNorm
      _ ≤ |K| * (|C| * halfNorm F) :=
        mul_le_mul_of_nonneg_left (hF.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hHalf))
          (abs_nonneg _)
      _ = (|K| * |C|) * halfNorm F := (mul_assoc _ _ _).symm
  · intro p
    rw [flightWaveEdge, stationWaveTest, faceOneBodyOfAmp_inner,
      T.symplectic _ _ (amplitude_valid c.quantum p) hF.1]

end QG.Scalar.Fields
