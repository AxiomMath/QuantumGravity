import QG.Scalar.Integration.Calibration.CalibrationComovingCharge
import Mathlib.Analysis.Calculus.MeanValue

/-! Signed subtraction of the two static expansions at fixed prior stage. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

/-- Comparing symbol derivatives along the exact finite load segment
controls its normalized increment. Uniformity only requires a single
derivative error bound throughout this segment. -/
theorem calibration_relativePacket_le {F E : ℝ → ℝ} {R η : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℝ F (Icc 0 (R⁻¹ ^ 2)))
    (hE : DifferentiableOn ℝ E (Icc 0 (R⁻¹ ^ 2)))
    (hSlope : ∀ t ∈ Icc 0 (R⁻¹ ^ 2),
      |derivWithin F (Icc 0 (R⁻¹ ^ 2)) t - derivWithin E (Icc 0 (R⁻¹ ^ 2)) t| ≤ η) :
    |R ^ 2 * ((F (R⁻¹ ^ 2) - F 0) - (E (R⁻¹ ^ 2) - E 0))| ≤ η := by
  let u := R⁻¹ ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 u) :
      HasDerivWithinAt (F - E) (derivWithin F (Icc 0 u) t - derivWithin E (Icc 0 u) t)
        (Icc 0 u) t := (hF t ht).hasDerivWithinAt.sub (hE t ht).hasDerivWithinAt
  have h := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv
    (fun t ht => by simpa only [Real.norm_eq_abs] using hSlope t ht)
    (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu] at h
  have hInverse : R ^ 2 * u = 1 := by
    dsimp only [u]
    rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
  change |R ^ 2 * ((F u - F 0) - (E u - E 0))| ≤ η
  rw [abs_mul, abs_of_nonneg (sq_nonneg R),
    show (F u - F 0) - (E u - E 0) = (F - E) u - (F - E) 0 by simp only [Pi.sub_apply]; ring]
  calc
    _ ≤ R ^ 2 * (η * u) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = η := by rw [mul_left_comm, hInverse, mul_one]

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {p : Prior}
  {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J}
  {a : ℝ} {n : ℕ}

/-- Static expansions on the original moved and fresh columns suffice
with a comparison of the symbol increments, the relative scalar
correction, and the signed covariance coefficient. The displayed
remainders are in the comoving energy units and have no extra factor of
R. The scalar price is only the change between the two readings. -/
theorem calibrationComovingFittedError_le (T : Control p w A a n)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) (R : ℝ) (s₀ : Amp)
    (F : ℝ → ℝ) (cMove cFresh Q : ℝ) {eMove eFresh eScalar eCov ePacket : ℝ}
    (hMove : let L := length c R
      let f := calibrationReferenceLabel (c := c) R (A.y a)
      let b := calibrationMoveLabel T R
      |calibrationComovingMean E sectors basis L (calibrationUnloaded T R s₀)
        (f + b) (dilate L s₀) - c.hbar * (R ^ 2 * F (R⁻¹ ^ 2) + cMove + Q)| ≤ eMove)
    (hFresh : |calibrationComovingGround (x := x) E sectors basis (length c R)
      (calibrationReferenceLabel (c := c) R (A.y a)) - c.hbar * (R ^ 2 * F 0 + cFresh)| ≤ eFresh)
    (hScalar : |cMove - cFresh| ≤ eScalar)
    (hCov : |Q - T.diff.contract T.mass.hessian / 2| ≤ eCov)
    (hPacket : |R ^ 2 * ((F (R⁻¹ ^ 2) - F 0) -
      (T.mass.energy (packet (A.y a) (multiplier T.diff T.mass • T.velocity) (R⁻¹ ^ 2)) -
        T.mass.energy (A.y a)))| ≤ ePacket) :
    |calibrationComovingFittedError T E sectors basis R s₀| ≤
      eMove + eFresh + c.hbar * (ePacket + eScalar + eCov) := by
  let f := calibrationReferenceLabel (c := c) R (A.y a)
  let b := calibrationMoveLabel T R
  let G := calibrationComovingGround (x := x) E sectors basis (length c R) f
  let M := calibrationComovingMean E sectors basis (length c R) (calibrationUnloaded T R s₀)
    (f + b) (dilate (length c R) s₀)
  let D := T.mass.energy (packet (A.y a) (multiplier T.diff T.mass • T.velocity) (R⁻¹ ^ 2)) -
    T.mass.energy (A.y a)
  let H := T.diff.contract T.mass.hessian / 2
  let X := M - c.hbar * (R ^ 2 * F (R⁻¹ ^ 2) + cMove + Q)
  let Y := G - c.hbar * (R ^ 2 * F 0 + cFresh)
  let Z := R ^ 2 * ((F (R⁻¹ ^ 2) - F 0) - D) + (cMove - cFresh) + (Q - H)
  have hZ : |Z| ≤ ePacket + eScalar + eCov := by
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hPacket hScalar)) hCov)
  change |M - G - c.hbar * (H + R ^ 2 * D)| ≤ _
  rw [show M - G - c.hbar * (H + R ^ 2 * D) = (X - Y) + c.hbar * Z by
    dsimp only [X, Y, Z]
    ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hMove hFresh)) ?_)
  rw [abs_mul, abs_of_pos c.quantum]
  exact mul_le_mul_of_nonneg_left hZ c.quantum.le

end QG.Scalar.Integration
