import QG.Canonical.BlackHoles.RadialAgreement
import QG.Scalar.Integration.Calibration.CalibrationFreeEnergyPlateau

/-! Exact mass on the actual radial reference and its calibration branch. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite QG.Canonical QG.Canonical.BH.Calibration
open QG.Scalar.Geometry

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
  (A : QG.Canonical.BH.Continuation g J)

/-- Every branch anchored at the original reference has its exact unit
mass at that date, irrespective of its off-reference lift. -/
theorem continuation_calibration_mass_eq_one (a : ℝ) (M : Branch (A.y a) (A.a a)) :
    M.energy (A.y a) = 1 := by
  rw [Branch.energy, M.base]
  exact QG.Canonical.BH.represents.energy (A.lift a)

/-- The actual reference data cannot be blank. The positive physical
scalar slice floor is bounded above by its original Fourier free energy. -/
theorem continuation_calibration_nonblank (a : ℝ) : normAmp (A.y a) ≠ 0 := by
  obtain ⟨d, hd, m, hm, hFloor⟩ := continuation_scalarSliceEnergy_floor A
    (K := {a}) isCompact_singleton
  have hy := (A.lift a).2.1
  have hNear : xNorm 6 (A.y a - A.y a) < d := by
    simpa only [sub_self, xNorm_zero] using hd
  intro hz
  have h := (hFloor a (by simp) (A.y a) hy hNear).trans
    (scalarSliceEnergy_le_freeEnergy (A.y a) hy)
  simp only [e₀, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
  exact hm.not_ge h

/-- The signed contraction on the original calibrated rays is divided
by exactly two, at both reference dates and at every fixed prior stage. -/
theorem continuation_calibration_multiplier_eq (a : ℝ) (M : Branch (A.y a) (A.a a))
    {p : Prior} {n : ℕ} (D : Difference p n (A.tangent a p.date)) :
    multiplier D M = -(D.contract M.hessian) / 2 := by
  simp only [multiplier, continuation_calibration_mass_eq_one A a M, mul_one]

end QG.Scalar.Integration
