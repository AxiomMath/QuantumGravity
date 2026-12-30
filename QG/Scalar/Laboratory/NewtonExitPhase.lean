import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Geometry.Dirichlet.HamiltonReadings
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! The commuting Newton phase on the unplaced fitted terminal centre. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Scalar.Fields (responseLargeKickCenterLabel)
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Geometry.Dirichlet (pair_sub_left x_sub)
open private pair_toAmp_right from QG.Scalar.Geometry.Dirichlet.HamiltonReadings
open private label_toAmp_amplitude xWeight_order_zero from QG.Scalar.Fields.Probes.Moments.ResponseClassical

/-- A commuting probe pairs to zero with the configuration drift of the
large-kick centre, so its scalar reading is the fitted energy reading. -/
theorem newton_exit_phase_eq {c : Constants} (A : Shear c) (h : Label)
    (hc : commutingShift h = 0) {Y : Amp} (hY : Amplitude (toAmp c Y))
    {L : ℝ} (hL : 0 < L) :
    2 * (pairAmp (responseLargeKickCenterLabel A hL (toAmp c Y))
      (amplitude c.hbar h)).im = ell c (amplitude c.hbar h) Y := by
  let p := amplitude c.hbar h
  let d := (dilationFrame hL).symm
    ((A.form (shift (dilate L (L • toAmp c Y)))).drift (-1 / c.hbar))
  have hp : Amplitude p := amplitude_valid c.quantum h
  have hShift : shift p = 0 := shift_zero_of_commuting c.quantum hc
  have hDrift : (pairAmp (configuration d) p).im = 0 := by
    have h := Boson.shift_inner d hp
    rw [hShift, inner_zero_right] at h
    linarith only [h]
  change 2 * (pairAmp (toAmp c Y + (L⁻¹ : ℂ) • configuration d) p).im = ell c p Y
  rw [pair_add_left hY (amplitude_smul _ (config_valid d)) hp, Complex.add_im,
    pair_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, hDrift, mul_zero, zero_mul, add_zero, add_zero,
    ell, pair_toAmp_right]

/-- The commuting terminal scalar error is bounded by the fitted `X 6`
error with a constant independent of the laboratory scale and the two centres. -/
theorem newton_exit_phase {c : Constants} (A : Shear c) (h : Label) (hc : commutingShift h = 0) :
    ∃ K ≥ (0 : ℝ), ∀ {y Y : Amp}, X 6 y → X 6 Y → Amplitude (toAmp c Y) →
      ∀ {L : ℝ} (hL : 0 < L),
        |2 * (pairAmp (responseLargeKickCenterLabel A hL (toAmp c Y))
          (amplitude c.hbar h)).im - ell c (amplitude c.hbar h) y| ≤ K * xNorm 6 (Y - y) := by
  let p := toAmp c (amplitude c.hbar h)
  have hp : Amplitude p := label_toAmp_amplitude c h
  have hX {u : Amp} (hu : X 6 u) : Amplitude u ∧ normAmp u ≤ xNorm 6 u := by
    simpa only [X, xNorm, xWeight_order_zero] using lower_X (n := 0) (Nat.zero_le 6) hu
  refine ⟨2 * normAmp p, mul_nonneg zero_le_two (Real.sqrt_nonneg _), ?_⟩
  intro y Y hy hY hValid L hL
  rw [newton_exit_phase_eq A h hc hValid hL]
  change |2 * (pairAmp Y p).im - 2 * (pairAmp y p).im| ≤ (2 * normAmp p) * xNorm 6 (Y - y)
  rw [← mul_sub, ← Complex.sub_im, ← pair_sub_left (hX hY).1 (hX hy).1 hp,
    abs_mul, abs_of_nonneg zero_le_two]
  have hDiff := hX (x_sub hY hy)
  calc
    _ ≤ 2 * ‖pairAmp (Y - y) p‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) zero_le_two
    _ ≤ 2 * (normAmp (Y - y) * normAmp p) :=
      mul_le_mul_of_nonneg_left (pair_bound hDiff.1 hp) zero_le_two
    _ ≤ 2 * (xNorm 6 (Y - y) * normAmp p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDiff.2 (Real.sqrt_nonneg _)) zero_le_two
    _ = _ := by ring

end QG.Scalar.Laboratory
