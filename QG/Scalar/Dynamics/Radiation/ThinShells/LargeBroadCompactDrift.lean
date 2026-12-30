import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadCompactBoost
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadDriftLipschitz

/-! Total boundedness of the weighted drift on the laboratory amplitude menu. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- At unit length, a totally bounded order-two menu with an order-six reserve
has totally bounded order-two drift. -/
theorem broad_compact_drift {c : Constants} (A : Shear c) {C : Set RealFrameAmbient}
    (hC : TotallyBounded C) (D : ℝ) :
    TotallyBounded {u : RealFrameAmbient | ∃ f : Amp, Amplitude f ∧
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) ∧
      ampLp (weightAmp (labelWeight 2) f) ∈ C ∧
      normAmp (weightAmp (labelWeight 6) f) ≤ D ∧
      ampLp (weightAmp (labelWeight 2)
        (responseLargeKickCenterLabel A (show (0 : ℝ) < 1 from zero_lt_one) f - f)) = u} := by
  let W (m : ℕ) (f : Amp) := weightAmp (labelWeight m) f
  let drift (f : Amp) := responseLargeKickCenterLabel A (L := 1) zero_lt_one f - f
  let F (f : Amp) := ampLp (W 4 f)
  let G (f : Amp) := ampLp (W 2 (drift f))
  let S : Set Amp := {f | Amplitude f ∧ (∀ m, Amplitude (W m f)) ∧
    ampLp (W 2 f) ∈ C ∧ normAmp (W 6 f) ≤ D}
  suffices hImage : TotallyBounded (G '' S) from hImage.subset <| by
    rintro _ ⟨f, hf, hw, hMem, hBound, rfl⟩
    exact ⟨f, ⟨hf, hw, hMem, hBound⟩, rfl⟩
  have hInput : TotallyBounded (F '' S) := (broad_compact_boost hC D).subset <| by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, rfl⟩
  obtain ⟨R, hR⟩ := hInput.isBounded.exists_norm_le
  obtain ⟨K, hK, hLip⟩ := broad_drift_lipschitz A 2
  obtain ⟨_, _, hDrift⟩ := kick_drift_weight A 2
  have hSize {f : Amp} (hf : f ∈ S) : normAmp (W 4 f) ≤ max R 0 := by
    rw [← ampLp_norm (hf.2.1 4)]
    exact (hR _ (mem_image_of_mem F hf)).trans (le_max_left _ _)
  have hValid {f : Amp} (hf : f ∈ S) : Amplitude (W 2 (drift f)) :=
    (hDrift zero_lt_one hf.1 (hf.2.1 4)).2.1
  have hDist (m : ℕ) {f g : Amp} (hf : Amplitude (W m f)) (hg : Amplitude (W m g)) :
      dist (ampLp (W m f)) (ampLp (W m g)) = normAmp (W m (f - g)) := by
    dsimp only [W] at *
    rw [dist_eq_norm, ← ampLp_sub hf hg, ampLp_norm (amplitude_sub hf hg), weightAmp_sub]
  apply Approximation.tb_lipschitz hInput (C := K * (2 * max R 0) + 1) (by positivity)
  intro f hf g hg
  have hSum : normAmp (W 4 (f + g)) ≤ 2 * max R 0 := by
    have hAdd : W 4 (f + g) = W 4 f + W 4 g := weighted_amp_add _ _ _
    rw [hAdd, ← ampLp_norm (amplitude_add (hf.2.1 4) (hg.2.1 4)),
      ampLp_add (hf.2.1 4) (hg.2.1 4)]
    refine (norm_add_le _ _).trans ?_
    rw [ampLp_norm (hf.2.1 4), ampLp_norm (hg.2.1 4), two_mul]
    exact add_le_add (hSize hf) (hSize hg)
  calc
    dist (G f) (G g) = normAmp (W 2 (drift f - drift g)) :=
      hDist 2 (hValid hf) (hValid hg)
    _ ≤ K * normAmp (W 4 (f + g)) * normAmp (W 4 (f - g)) :=
      hLip zero_lt_one hf.1 hg.1 hf.2.1 hg.2.1
    _ ≤ (K * (2 * max R 0) + 1) * dist (F f) (F g) := by
      rw [show dist (F f) (F g) = _ from hDist 4 (hf.2.1 4) (hg.2.1 4)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hSum hK).trans (le_add_of_nonneg_right zero_le_one))
        (Real.sqrt_nonneg _)

end QG.Scalar.Dynamics.Radiation
