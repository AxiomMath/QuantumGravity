import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft
import QG.Scalar.Fields.Newton.Activation.NewtonSlackColumn
import QG.Scalar.Fields.Newton.Activation.NewtonPolynomialColumn

/-! Approximate the physical slack gate at the measured classical point. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical.CellRegion
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private trialOrderedAbsSine trialOrderedAbsCosine trialOrderedAbsDefect
  trialOrderedLengthBound_nonneg from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

set_option autoImplicit false

/-- The scalar slack gate uses the same measured symbols and biased slack
as the physical operator. -/
def newtonGateValue (a h : ℝ) (p : ℝ[X]) (z : ℝ × ℝ × ℝ) (m : ℝ) : ℝ :=
  let j := trialOrderedSineSymbol a z
  let k := trialOrderedCosineSymbol a z
  let t := trialOrderedDefectSymbol a h z
  j ^ 2 + k * t * p.eval (m + trialOrderedLengthSymbol a h z) * t * k

/-- The three contractive reads contribute six column errors, and the
polynomial charges the mass and length errors at its scalar slope. -/
theorem newton_gate_column {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ)
    (q r h a : ℝ) (ha : 0 < a) (p : ℝ[X]) {M : Op x.H} (hM : IsSelfAdjoint M)
    {B : ℝ} (hB : ‖M‖ + trialOrderedLengthBound h a ≤ B)
    (hp : ∀ s ∈ Icc (-B) B, p.eval s ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ × ℝ} {m D δ : ℝ} {u : x.H.E}
    (hCentre : |m + trialOrderedLengthSymbol a h z| ≤ B) (hD : 0 ≤ D)
    (hSlope : ∀ s ∈ Icc (-B) B,
      |p.eval s - p.eval (m + trialOrderedLengthSymbol a h z)| ≤
        D * |s - (m + trialOrderedLengthSymbol a h z)|)
    (hMass : ‖M u - m • u‖ ≤ 10 * δ)
    (heJ : ‖trialOrderedRead x F j q r h (trialOrderedSineSymbol a) 1 u -
      trialOrderedSineSymbol a z • u‖ ≤ δ)
    (heK : ‖trialOrderedRead x F j q r h (trialOrderedCosineSymbol a) 1 u -
      trialOrderedCosineSymbol a z • u‖ ≤ δ)
    (heU : ‖trialOrderedRead x F j q r h (trialOrderedDefectSymbol a h) 1 u -
      trialOrderedDefectSymbol a h z • u‖ ≤ δ)
    (heL : ‖trialOrderedRead x F j q r h (trialOrderedLengthSymbol a h) (trialOrderedLengthBound h a) u -
      trialOrderedLengthSymbol a h z • u‖ ≤ δ) :
    let W := trialOrderedPhysicalGate x F j q r h a p M
    let w := newtonGateValue a h p z m
    ‖W‖ ≤ 1 ∧ ‖1 - W‖ ≤ 1 ∧ w ∈ Icc (0 : ℝ) 1 ∧ ‖W u - w • u‖ ≤ (6 + D * 11) * δ := by
  intro W w
  let J := trialOrderedRead x F j q r h (trialOrderedSineSymbol a) 1
  let K := trialOrderedRead x F j q r h (trialOrderedCosineSymbol a) 1
  let U := trialOrderedRead x F j q r h (trialOrderedDefectSymbol a h) 1
  let L := trialOrderedRead x F j q r h (trialOrderedLengthSymbol a h) (trialOrderedLengthBound h a)
  let S := trialOrderedPhysicalSlack x F j q r h a M
  let b := m + trialOrderedLengthSymbol a h z
  have hJ : ‖J‖ ≤ 1 :=
    trialOrderedRead_norm x F j q r h (trialOrderedSineSymbol_measurable a) zero_le_one
  have hK : ‖K‖ ≤ 1 :=
    trialOrderedRead_norm x F j q r h (trialOrderedCosineSymbol_measurable a) zero_le_one
  have hU : ‖U‖ ≤ 1 :=
    trialOrderedRead_norm x F j q r h (trialOrderedDefectSymbol_measurable a h) zero_le_one
  have hS : IsSelfAdjoint S := hM.add
    (trialOrderedRead_selfAdjoint x F j q r h (trialOrderedLengthSymbol_measurable a h)
      (trialOrderedLengthBound_nonneg h a ha))
  have hSN : ‖S‖ ≤ B := (trialOrderedPhysicalSlack_norm x F j q r h a ha M).trans hB
  have hPv : p.eval b ∈ Icc (0 : ℝ) 1 := hp b (abs_le.mp hCentre)
  have hP : ‖Polynomial.aeval S p‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial x.H.E with he | he
    · rw [show Polynomial.aeval S p = 0 from Subsingleton.elim _ _, norm_zero]
      exact zero_le_one
    · rw [← cfc_polynomial p S hS]
      apply norm_cfc_le zero_le_one
      intro s hs
      have hs' : s ∈ Icc (-B) B := by
        apply abs_le.mp
        rw [← Real.norm_eq_abs]
        exact (spectrum.norm_le_norm_of_mem hs).trans hSN
      rw [Real.norm_of_nonneg (hp s hs').1]
      exact (hp s hs').2
  have hSCol : ‖S u - b • u‖ ≤ 11 * δ := by
    change ‖(M + L) u - (m + trialOrderedLengthSymbol a h z) • u‖ ≤ _
    rw [add_apply, add_smul, add_sub_add_comm]
    exact ((norm_add_le _ _).trans (add_le_add hMass heL)).trans_eq (by ring)
  have hPCol : ‖(Polynomial.aeval S p) u - p.eval b • u‖ ≤ D * (11 * δ) :=
    (newton_polynomial_column hS hSN p hD hSlope u).trans (mul_le_mul_of_nonneg_left hSCol hD)
  have hTrig : trialOrderedSineSymbol a z ^ 2 + trialOrderedCosineSymbol a z ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (trialOrderedMeasuredAngle a z)
  have hw : w ∈ Icc (0 : ℝ) 1 := newton_slack_scalar hTrig (trialOrderedAbsDefect h a z) hPv
  obtain ⟨_, _, hW, hW'⟩ := trialOrderedPhysicalGate_spec x F j q r h a ha p hM hB hp
  refine ⟨hW, hW', hw, ?_⟩
  have hCol := newton_slack_column p hJ hK hU hP (trialOrderedAbsSine a z) (trialOrderedAbsCosine a z)
    (trialOrderedAbsDefect h a z) ((abs_of_nonneg hPv.1).trans_le hPv.2) heJ heK heU hPCol
  exact hCol.trans_eq (by ring)

end QG.Scalar.Fields
