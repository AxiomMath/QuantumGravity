import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredColumns
import QG.Scalar.Laboratory.Communication.Offers.ScaledGate
import QG.Scalar.Laboratory.Communication.Offers.CircleOpenedCost

/-! The actual centre wait conjugates to the unit-circle wait at the
normalized signed duration. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition NormedSpace Canonical.Timing QG.Scalar.Laboratory
open ScalarModel.Lab (centres)
open ScaledGate (carryLinear_apply)
open private carry_exp from QG.Scalar.Laboratory.Communication.Offers.ScaledGate

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

/-- Conjugate the physical centre wait, including negative durations,
by the same unitary carrying the dial generator. -/
theorem lowWait_at_centres_carry (U : StockBand A j ε) (hB : U.B = LabTriangle.triangle)
    (J : Unitary x.H x.H) {d : Op x.H} (hd : IsSelfAdjoint d) (hDrive : U.d = carry J d)
    (t : ℝ) (v : x.H.E) :
    lowWait U centres t (J v) = J (circleWait d hd (t / physicalS j) v) := by
  rw [lowWait_at_centres U hB, hDrive, circleWait, faceClippedUnitary_apply, faceClippedEvolution]
  have hCarry : carry J (-(t / physicalS j) • (Complex.I • d)) =
      -(t / physicalS j) • (Complex.I • carry J d) := by
    simp only [← carryLinear_apply, ← Complex.coe_smul, map_smul]
  rw [← hCarry, ← carry_exp, carryAt]
  simp only [neg_smul, one_smul, smul_neg]

end QG.Scalar.Measurements.Laboratory
