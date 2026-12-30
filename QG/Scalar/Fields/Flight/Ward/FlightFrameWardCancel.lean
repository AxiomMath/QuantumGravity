import QG.Scalar.Fields.Flight.Ward.FlightFrameWardLocal
import QG.Scalar.Measurements.NullFaces.Curvature.StationShiftGauge

/-! Cancellation of the orbit columns in the local even cut read. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory QG.Scalar.Measurements.Stations

open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarB seedHighPolarM seedHighPolarY seedHighPolarW
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem flight_frame_ward_cancel
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (H : Harmonics) (j : ModeIndex) (h : Source)
    (L : SeedMasterLowChart P) {p : QuotientPoint} (hp : p ∈ L.positive)
    (W : SeedMasterAmplitude) (q : Duo) :
    let Y := flightFrameWardLocal P hχ hz H j h p
    seedMasterReducedH c (angular j) W.shear W.scalar p =
      Y.1 + seedHighPolarB P (angular j) p *ᵥ q →
    seedMasterReducedMomentum P (angular j) W.shear W.scalar W.shift W.lapse W.clock p =
      Y.2 + seedHighPolarM P (angular j) p *ᵥ q →
    W.evenColumn P true j p (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar =
      flightFrameWardEven P hχ hz H j h p := by
  intro Y hH hM
  by_cases hZero : j.degree = 0
  · have ha : angular j = 0 := by simp [angular, hZero]
    have hPolar : j.type ≠ .polar := by
      intro hj
      have hHigh := j.high (by simp [hj])
      omega
    have hH₁ : p.2 * W.scalar p = Y.1 1 + monopoleG P p * q 1 := by
      simpa [ha, seedMasterReducedH, seedHighPolarB, polarColumns, seedHighPolarY,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hH 1
    have hM₁ : seedMasterMonopoleMomentum P W.scalar W.lapse W.clock p =
        Y.2 1 + (monopoleG P p)^2 * q 1 := by
      simpa [ha, seedMasterReducedMomentum, seedMasterReducedH, seedMasterReducedP₀,
        seedMasterMonopoleMomentum, seedHighPolarM, polarEntries, seedHighPolarY,
        seedHighPolarW, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hM 1
    simp only [SeedMasterAmplitude.evenColumn, flightFrameWardEven, reduceCtorEq,
      false_and, ite_false, ite_eq_left hZero, ite_eq_right hPolar, Matrix.cons_val_one]
    change (p.2 * W.scalar p - monopoleG P p *
      (seedMasterMonopoleMomentum P W.scalar W.lapse W.clock p / (monopoleG P p)^2)) /
        Real.sqrt c.hbar =
      (Y.1 1 - monopoleG P p * (Y.2 1 / (monopoleG P p)^2)) / Real.sqrt c.hbar
    rw [hH₁, hM₁]
    congr 1
    field_simp [L.g_ne hp]
    ring
  · have hDet : IsUnit (seedHighPolarM P (angular j) p).det := by
      by_cases hHigh : 2 ≤ j.degree
      · exact isUnit_iff_ne_zero.mpr (P.seedMaster_det_pos hχ hz
          (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 6) (seedMasterEven_angular_ge hHigh))
          (L.patch hχ hz hp)).ne'
      · rw [show angular j = 2 by norm_num [angular, show j.degree = 1 by omega]]
        exact L.det_unit hp
    simp only [SeedMasterAmplitude.evenColumn, flightFrameWardEven, reduceCtorEq,
      false_and, ite_false, ite_eq_right hZero, seedMasterTransform, seedMasterOrbit]
    rw [hH, hM, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet,
      Matrix.one_mulVec, Matrix.mulVec_add, add_sub_add_right_eq_sub]

end QG.Scalar.Fields
