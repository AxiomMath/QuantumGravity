import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement

/-! The affine frame and quadratic residual of the unplaced Newton opening. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Integration
open private compact_weighted_bound from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

/-- The unplaced opening has an exact displaced comoving frame with one
common phase on all incident vectors. -/
theorem newton_initial_frame {c : Constants} {x : Realized c}
    (F : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) {L : ℝ} (hL : 0 < L) :
    let f := amplitude c.hbar z
    let D := responseLargeKickCenterLabel A hL f
    let Q := (responseLargeKickQuadratic A hL f).action S B (-1 / c.hbar)
    let T := (S.scaling L).trans (F.regular.trans F.particle)
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ v : x.H.E,
      newtonUnplaced F A S B L z v = ζ • T (S.displacement (L • D) (Q v)) := by
  intro f D Q T
  obtain ⟨_, ζ, hζ, hFactor⟩ :=
    response_large_kick_displaced_center A S B hL (amplitude_valid c.quantum z)
  refine ⟨ζ, hζ, fun v => ?_⟩
  change (F.regular.trans F.particle) (A.W S B (L • dilate L f) (S.scaling L v)) =
    ζ • (F.regular.trans F.particle) (S.scaling L (S.displacement (L • D) (Q v)))
  rw [show L • dilate L f = dilate L (L • f) from (dilate_smul_amp L L f).symm,
    hFactor v, map_smul]

/-- The quadratic residual preserves each fixed incident joint graph order
with arbitrarily small power loss, uniformly on compact label sets. -/
theorem newton_initial_residual_graph {c : Constants} {H : Hilbert}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) (D : Set Label)
    (hD : IsCompact D) (m : ℕ) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) z, z ∈ D →
      ∀ v y : H.E, Graph ((S.jointEnergy c.hbar 1).power m) v y →
        let Q := (responseLargeKickQuadratic A hL (amplitude c.hbar z)).action S B (-1 / c.hbar)
        (S.jointEnergy c.hbar 1).graphBound m (Q v) (L ^ δ * ‖y‖) := by
  obtain ⟨N, hN, hBound⟩ := compact_weighted_bound c D hD (2 * (m + 2))
  obtain ⟨C, hC, hQuadratic⟩ := RegisteredQuiet.quadratic_power A S B hN m
  let n := 3 * m * (2 * (m + 2))
  intro δ hδ
  have hLog : ∀ᶠ L : ℝ in atTop, RegisteredQuiet.scaleCost L ^ n ≤ C⁻¹ * L ^ δ := by
    simpa only [mul_one] using scaleCost_pow_eventually_le one_pos hδ (inv_pos.mpr hC) n
  filter_upwards [hLog] with L hLog
  intro hL z hz v y hy Q
  obtain ⟨s, hs, hsN⟩ := hQuadratic hL (amplitude_valid c.quantum z)
    (fun j => weighted_amplitude_valid j c.quantum z) (hBound z hz) hy
  refine ⟨s, hs, hsN.trans ?_⟩
  calc
    C * RegisteredQuiet.scaleCost L ^ n * ‖y‖ ≤ C * (C⁻¹ * L ^ δ) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hC.le) (norm_nonneg _)
    _ = L ^ δ * ‖y‖ := by rw [← mul_assoc C C⁻¹, mul_inv_cancel₀ hC.ne', one_mul]

end QG.Scalar.Fields
