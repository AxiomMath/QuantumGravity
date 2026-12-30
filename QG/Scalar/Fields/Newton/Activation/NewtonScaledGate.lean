import QG.Scalar.Fields.Newton.Activation.NewtonGateColumn

/-! Column estimate for the gate with the normalized mass operator. -/

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical.CellRegion

set_option autoImplicit false

/-- Scaling the mass operator and its scalar reading together preserves the
gate conclusions with the larger of one and the mass normalization as the error factor. -/
theorem newton_scaled_gate {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ)
    (q r h a : ℝ) (ha : 0 < a) (p : ℝ[X]) {M : Op x.H} (hM : IsSelfAdjoint M)
    {B C : ℝ} (hMN : ‖M‖ ≤ C) (hB : (c.mass⁻¹ ^ 3) * C + trialOrderedLengthBound h a ≤ B)
    (hp : ∀ s ∈ Icc (-B) B, p.eval s ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ × ℝ} {m D δ : ℝ} {u : x.H.E}
    (hCentre : |(c.mass⁻¹ ^ 3) * m + trialOrderedLengthSymbol a h z| ≤ B) (hD : 0 ≤ D)
    (hSlope : ∀ s ∈ Icc (-B) B,
      |p.eval s - p.eval ((c.mass⁻¹ ^ 3) * m + trialOrderedLengthSymbol a h z)| ≤
        D * |s - ((c.mass⁻¹ ^ 3) * m + trialOrderedLengthSymbol a h z)|)
    (hMass : ‖M u - m • u‖ ≤ 10 * δ)
    (heJ : ‖trialOrderedRead x F j q r h (trialOrderedSineSymbol a) 1 u -
      trialOrderedSineSymbol a z • u‖ ≤ δ)
    (heK : ‖trialOrderedRead x F j q r h (trialOrderedCosineSymbol a) 1 u -
      trialOrderedCosineSymbol a z • u‖ ≤ δ)
    (heU : ‖trialOrderedRead x F j q r h (trialOrderedDefectSymbol a h) 1 u -
      trialOrderedDefectSymbol a h z • u‖ ≤ δ)
    (heL : ‖trialOrderedRead x F j q r h (trialOrderedLengthSymbol a h) (trialOrderedLengthBound h a) u -
      trialOrderedLengthSymbol a h z • u‖ ≤ δ) :
    let W := trialOrderedPhysicalGate x F j q r h a p ((c.mass⁻¹ ^ 3) • M)
    let w := newtonGateValue a h p z ((c.mass⁻¹ ^ 3) * m)
    ‖W‖ ≤ 1 ∧ ‖1 - W‖ ≤ 1 ∧ w ∈ Icc (0 : ℝ) 1 ∧
      ‖W u - w • u‖ ≤ (6 + D * 11) * (max 1 (c.mass⁻¹ ^ 3) * δ) := by
  let b := (c.mass⁻¹ ^ 3)
  have hb : 0 ≤ b := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  have hM' : IsSelfAdjoint (b • M) :=
    IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (star_trivial b)) hM
  have hB' : ‖b • M‖ + trialOrderedLengthBound h a ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg hb]
    calc
      _ ≤ b * C + trialOrderedLengthBound h a := add_le_add (mul_le_mul_of_nonneg_left hMN hb) le_rfl
      _ ≤ B := hB
  have hδ : 0 ≤ δ := (norm_nonneg _).trans heJ
  have hδ' : δ ≤ max 1 b * δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 b) hδ
  have hMass' : ‖(b • M) u - (b * m) • u‖ ≤ 10 * (max 1 b * δ) := by
    rw [smul_apply, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hb]
    calc
      _ ≤ b * (10 * δ) := mul_le_mul_of_nonneg_left hMass hb
      _ = 10 * (b * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right 1 b) hδ) (by norm_num)
  exact newton_gate_column x F j q r h a ha p hM' hB' hp hCentre hD hSlope hMass'
    (heJ.trans hδ') (heK.trans hδ') (heU.trans hδ') (heL.trans hδ')

end QG.Scalar.Fields
