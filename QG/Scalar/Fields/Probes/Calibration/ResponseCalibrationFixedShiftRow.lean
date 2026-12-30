import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMiddleCountCuts
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularDiagonal
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowBounds

/-! Signed mark costs and the exterior annular mass in the fixed-shift price. -/

noncomputable section
set_option quotPrecheck false
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open QG.Scalar.Scattering.ParticleCalibration
open private responseCalibration_sevenScale_sum from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSignedSum

/-- Each signed row has exactly one marked slot. The sign affects the
coefficient and leaves its norm price unchanged. -/
theorem responseCalibration_signed_mark_product (c : Constants) {k l : ℕ}
    (ω : Fin l ⊕ Fin k ≃ Fin 5) (a t : ℝ) (s : Fin 3 → ℝ)
    (p : ResponseCalibrationSevenSlots) :
    (∏ i : ResponseCalibrationSevenSlots, responseCalibrationMarkCost c
      (responseCalibrationSevenScale a t s i) (responseCalibrationPositionMark ω (some p) i)) =
      2 * c.hbar * responseCalibrationSevenScale a t s p := by
  rw [Finset.prod_eq_single p]
  · simp [responseCalibrationPositionMark, responseCalibrationSevenMark, responseCalibrationMarkCost]
    ring
  · intro i _ hi
    simp [responseCalibrationPositionMark, responseCalibrationSevenMark, hi, responseCalibrationMarkCost]
  · simp

/-- The sum of signed costs has the stated (1+a+t) price when all three
cubic radii stay in a common bounded window. -/
theorem responseCalibration_signed_mark_sum_le (c : Constants) {k l : ℕ}
    (ω : Fin l ⊕ Fin k ≃ Fin 5) {a t H : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hH : 0 ≤ H)
    (s : Fin 3 → ℝ) (hs : ∀ i, s i ≤ H) :
    (∑ p : ResponseCalibrationSevenSlots, ∏ i : ResponseCalibrationSevenSlots,
      responseCalibrationMarkCost c (responseCalibrationSevenScale a t s i)
        (responseCalibrationPositionMark ω (some p) i)) ≤
      (2 * c.hbar * (2 + 3 * H)) * (1 + a + t) := by
  simp_rw [responseCalibration_signed_mark_product, ← Finset.mul_sum]
  rw [responseCalibration_sevenScale_sum]
  have h : 2*a + 2*t + s 0 + s 1 + s 2 ≤ (2 + 3*H) * (1+a+t) := by
    nlinarith only [hs 0, hs 1, hs 2, mul_nonneg ha hH, mul_nonneg ht hH]
  exact ((mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) c.quantum.le))).trans_eq (by ring)

end QG.Scalar.Fields

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition
open private sectorMass_le rowCut_contract from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowBounds

/-- The exterior price on a sharp occupied annulus, without the mark
cost. The energy projection is the original contractive row cut. -/
theorem installedPositionAnnularMass_divided_le (c : Constants) {j : ℕ}
    (B : Assignment j) {r : ℝ} (D : ℝ) {H : Hilbert} (S : Sectors H)
    (m k n : ℕ) (x : H.E) :
    let a := radius B.1
    let q := min 1 a⁻¹ * (a * n / r^2)
    Real.sqrt (installedPositionAnnularMass c B r D S m k n x) ≤
      (Real.sqrt (2 * c.hbar) * Real.sqrt q) * ‖x‖ := by
  intro a q
  let y := responseCalibrationRowCut S c r D x
  let X := (sectorInner (S.wave (1+(k+m)) y) (S.wave (1+(k+m)) y)).re
  have ha : 0 ≤ a := (radius_pos B.1).le
  have hq : 0 ≤ q := mul_nonneg (le_min zero_le_one (inv_nonneg.mpr ha))
    (div_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) (sq_nonneg _))
  have h₂ : 0 ≤ 2 * c.hbar := mul_nonneg (by norm_num) c.quantum.le
  have hX : X ≤ ‖x‖^2 := (sectorMass_le S (1+(k+m)) y).trans
    (pow_le_pow_left₀ (norm_nonneg _) (rowCut_contract S c r D x) 2)
  have hEq : installedPositionAnnularMass c B r D S m k n x = (2 * c.hbar * q) * X := by
    unfold installedPositionAnnularMass q X
    ring
  rw [hEq]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hX (mul_nonneg h₂ hq))).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg h₂ hq), Real.sqrt_mul h₂, Real.sqrt_sq (norm_nonneg _)]

end QG.Scalar.Scattering.ParticleCalibration
