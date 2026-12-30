import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthProjection
import QG.Scalar.Measurements.Stations.Recovery.StationBandCorrect

/-! Skew correction of projected columns and stability of the projection error. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.StationFlags

set_option autoImplicit false

/-- Project the actual columns into the fixed azimuthal space, then correct
their skew pairing there with uniform ordinary Lebesgue L² error. -/
theorem StationAzimuthBasis.correct {H : Harmonics} (B : StationAzimuthBasis H)
    (q : Finset ℕ) (D : Set ℝ) {ι : Type} [Fintype ι] (f : AxisIndex ι → Amp)
    {M η ε : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hε : 0 < ε)
    (hShift : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hNorm : ∀ i, normAmp (f i) ≤ M)
    (hTail : ∀ i, ‖ampLp (f i) - (B.space q D).starProjection (ampLp (f i))‖ ≤ η)
    (hSmall : StationFrameCorrectionBounds ι M η ε) :
    ∃ g : AxisIndex ι → Amp, Shift (fun i => g (i,false)) (fun i => g (i,true)) ∧
      ∀ i, ampLp (g i) ∈ B.space q D ∧ normAmp (g i - f i) ≤ ε := by
  let raw (i : AxisIndex ι) := frameRep ((B.space q D).starProjection (ampLp (f i)))
  refine stationBandCorrect (B.space q D) f raw hM hη hε hShift hNorm ?_ hSmall
  intro i
  obtain ⟨hRaw, hRep⟩ := B.projected q D (ampLp (f i))
  change Amplitude (raw i) at hRaw
  change ampLp (raw i) = (B.space q D).starProjection (ampLp (f i)) at hRep
  refine ⟨hRaw, ?_, ?_⟩
  · rw [hRep]
    exact (B.space q D).starProjection_apply_mem _
  · have hf := stationAxis_valid hShift i
    rw [← ampLp_norm (amplitude_sub hRaw hf), ampLp_sub hRaw hf, hRep, norm_sub_rev]
    exact hTail i

/-- A change of amplitude increases the distance to the complete complex
subspace by at most the ordinary Lebesgue L² norm of the change. -/
theorem stationBandDistance (V : Submodule ℂ RealFrameAmbient) [CompleteSpace V]
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ‖ampLp f - V.starProjection (ampLp f)‖ ≤
      normAmp (f-g) + ‖ampLp g - V.starProjection (ampLp g)‖ := by
  calc
    ‖ampLp f - V.starProjection (ampLp f)‖ = Metric.infDist (ampLp f) (V : Set RealFrameAmbient) := by
      rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
    _ ≤ dist (ampLp f) (V.starProjection (ampLp g)) :=
      Metric.infDist_le_dist_of_mem (V.starProjection_apply_mem _)
    _ ≤ dist (ampLp f) (ampLp g) + dist (ampLp g) (V.starProjection (ampLp g)) :=
      dist_triangle _ _ _
    _ = _ := by rw [dist_eq_norm, ← ampLp_sub hf hg, ampLp_norm (amplitude_sub hf hg), dist_eq_norm]

end QG.Scalar.Measurements.Stations
