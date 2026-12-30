import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Laboratory.Controls.ScoreModes
import QG.Scalar.Measurements.Area.Traces.Approx

/-! Annular label approximation with a uniform bound at the chosen energy order. -/

open QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields (annular_approx_amp annularAmplitude_exists_label)
open QG.Scalar.Geometry (lower_X xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order xWeight_sub)
open private annular_xWeight annular_weight_away bracket_pos bracket_contDiff
  from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private xWeight_unweight from QG.Scalar.Geometry.Flow.ScaleLimit
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes
open private energy_weight from QG.Scalar.Measurements.Area.Traces.Approx

set_option autoImplicit false

/-- One label approximates the smooth amplitude in the physical and
order-`j` norms while controlling its order-`J` energy. -/
theorem stationWardApproxLabel (c : Constants) {f : Amp} (hf : SmoothEnergy f)
    (j J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Label, Annular (amplitude c.hbar w) ∧
      xNorm j (amplitude c.hbar w - f) ≤ ε ∧ normAmp (amplitude c.hbar w - f) ≤ ε ∧
      xNorm J (energyData c w) ≤ 1 + Real.sqrt c.hbar * xNorm (J+1) f := by
  let n := max j (J + 1)
  let δ := min ε (1 / (1 + Real.sqrt c.hbar))
  have hDen : 0 < 1 + Real.sqrt c.hbar := by positivity
  have hδ : 0 < δ := lt_min hε (div_pos zero_lt_one hDen)
  have hSmall : Real.sqrt c.hbar * δ ≤ 1 := by
    have h := (le_div_iff₀ hDen).mp (min_le_right ε (1 / (1 + Real.sqrt c.hbar)))
    change δ * (1 + Real.sqrt c.hbar) ≤ 1 at h
    nlinarith only [h, hδ.le]
  have hfWeighted : Amplitude (xWeight n f) := hf n
  obtain ⟨u, hu, hNear⟩ := annular_approx_amp hfWeighted hδ
  let g := weightedAmp u (fun k => (bracket k ^ n)⁻¹)
  have hg : Annular g := by
    refine annular_weight_away hu (fun m _ _ => ?_)
    exact (((bracket_contDiff m).pow n).inv fun k => pow_ne_zero n (bracket_pos k).ne').contDiffAt
  have hWeight : xWeight n g = u := xWeight_unweight n u
  have hErrX : X n (g - f) := by
    rw [X, xWeight_sub, hWeight]
    exact amplitude_sub hu.1 hfWeighted
  have hErr : xNorm n (g - f) ≤ δ := by
    rw [xNorm, xWeight_sub, hWeight, ← ampLp_norm (amplitude_sub hu.1 hfWeighted),
      ampLp_sub hu.1 hfWeighted, norm_sub_rev, ← ampLp_sub hfWeighted hu.1,
      ampLp_norm (amplitude_sub hfWeighted hu.1)]
    exact hNear.le
  have hjErr := (lower_X (le_max_left j (J + 1)) hErrX).2.trans hErr
  have hJErr := lower_X (le_max_right j (J + 1)) hErrX
  have hJBound : xNorm (J+1) g ≤ xNorm (J+1) f + δ := by
    have h := xNorm_add_le hJErr.1 (hf (J+1))
    rw [sub_add_cancel] at h
    linarith only [h, hJErr.2.trans hErr]
  obtain ⟨w, hw⟩ := annularAmplitude_exists_label c.quantum hg (score_screen hg)
  refine ⟨w, hw ▸ hg, ?_, ?_, ?_⟩
  · rw [hw]
    exact hjErr.trans (min_le_left _ _)
  · rw [hw]
    exact ((amplitude_norm_of_order hErrX).2.trans hErr).trans (min_le_left _ _)
  · rw [energyData, hw]
    calc
      _ ≤ Real.sqrt c.hbar * xNorm (J+1) g := (energy_weight c (annular_xWeight hg (J+1)).1).2
      _ ≤ Real.sqrt c.hbar * (xNorm (J+1) f + δ) :=
        mul_le_mul_of_nonneg_left hJBound (Real.sqrt_nonneg _)
      _ ≤ _ := by rw [mul_add]; linarith only [hSmall]

end QG.Scalar.Measurements.Stations
