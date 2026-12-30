import QG.Scalar.Dynamics.Radiation.SoftModes.BroadChargeDifferential

/-! Differential of a compactly supported energy-dominated reading. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open private pair_move_weight from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private labelWeight_nonneg labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private broad_charge_weight_continuous
  from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadChargeContinuous
open private broad_linear_weight_smul from QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadLinear

set_option autoImplicit false

private theorem high_reading_label_bound (c : Constants) {w : Space3 → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hW : ∀ k, |w k| ≤ K * (c.hbar * ‖k‖))
    (hSupp : ∃ M : ℝ, ∀ k, w k ≠ 0 → ‖k‖ ≤ M) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k, |labelWeight m k * w k| ≤ C := by
  obtain ⟨M, hM⟩ := hSupp
  let radius := max M 0
  have hRadius : 0 ≤ radius := le_max_right _ _
  let C := (K * c.hbar) * ((1 + radius)^m * (radius + radius^(1/4 : ℝ)))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg hK c.quantum.le)
      (mul_nonneg (pow_nonneg (add_nonneg zero_le_one hRadius) _)
        (add_nonneg hRadius (Real.rpow_nonneg hRadius _)))
  refine ⟨C, hC, fun k => ?_⟩
  by_cases hwk : w k = 0
  · simpa only [hwk, mul_zero, abs_zero] using hC
  have hk : k ≠ 0 := by
    intro hk
    have hZero : |w k| ≤ 0 := by simpa only [hk, norm_zero, mul_zero] using hW k
    exact hwk (abs_eq_zero.mp (le_antisymm hZero (abs_nonneg _)))
  have hPos := norm_pos_iff.mpr hk
  have hCap : ‖k‖ ≤ radius := (hM k hwk).trans (le_max_left M 0)
  have hPoly : (1 + ‖k‖)^m ≤ (1 + radius)^m :=
    pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hCap) m
  have hRadial : ‖k‖ + ‖k‖^(1/4 : ℝ) ≤ radius + radius^(1/4 : ℝ) :=
    add_le_add hCap (Real.rpow_le_rpow hPos.le hCap (by norm_num))
  have hCancel : (1 + ‖k‖^(-3/4 : ℝ)) * ‖k‖ = ‖k‖ + ‖k‖^(1/4 : ℝ) := by
    rw [add_mul, one_mul, ← Real.rpow_add_one hPos.ne', show (-3/4 : ℝ) + 1 = 1/4 by norm_num]
  rw [abs_mul, abs_of_nonneg (labelWeight_nonneg m k)]
  calc
    _ ≤ labelWeight m k * (K * (c.hbar * ‖k‖)) :=
      mul_le_mul_of_nonneg_left (hW k) (labelWeight_nonneg m k)
    _ = (K * c.hbar) * ((1 + ‖k‖)^m * ((1 + ‖k‖^(-3/4 : ℝ)) * ‖k‖)) := by
      rw [labelWeight]
      ring
    _ ≤ C := by
      rw [hCancel]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hPoly hRadial (by positivity) (by positivity))
        (mul_nonneg hK c.quantum.le)

/-- A bounded support and one power of momentum control every label
weight of the reading on arbitrary continuous screened amplitude paths. -/
theorem high_reading_differential (c : Constants) {w : Space3 → ℝ} (hw : Measurable w)
    {K : ℝ} (hK : 0 ≤ K) (hW : ∀ k, |w k| ≤ K * (c.hbar * ‖k‖))
    (hSupp : ∃ M : ℝ, ∀ k, w k ≠ 0 → ‖k‖ ≤ M) (I : Set ℝ) :
    BroadDifferential I (fun _ x => Complex.I • weightAmp w x.val) := by
  constructor
  · intro x hc
    have hx (s : ℝ) := (x s).2
    obtain ⟨C, hC, hBound⟩ := high_reading_label_bound c hK hW hSupp 0
    have hPlain (k : Space3) : |w k| ≤ C := calc
      _ = 1 * |w k| := (one_mul _).symm
      _ ≤ labelWeight 0 k * |w k| :=
        mul_le_mul_of_nonneg_right (labelWeight_ge_one 0 k) (abs_nonneg _)
      _ = |labelWeight 0 k * w k| := by rw [abs_mul, abs_of_nonneg (labelWeight_nonneg 0 k)]
      _ ≤ C := hBound k
    obtain ⟨hValid, hContinuous⟩ := broad_charge_weight_continuous hx hc hw hC hPlain
    have hWeighted (m : ℕ) :
        (∀ s, Amplitude (weightAmp (labelWeight m) (Complex.I • weightAmp w (x s).1))) ∧
        ContinuousOn (fun s => ampLp (weightAmp (labelWeight m)
          (Complex.I • weightAmp w (x s).1))) I := by
      obtain ⟨B, hB, hDom⟩ := high_reading_label_bound c hK hW hSupp m
      obtain ⟨hAmp, hCont⟩ := broad_charge_weight_continuous hx hc
        ((LabelBounds.measurable_labelWeight m).mul hw) hB hDom
      refine ⟨fun s => ?_, (hCont.const_smul Complex.I).congr fun s _ => ?_⟩
      · rw [broad_linear_weight_smul]
        exact amplitude_smul _ (hAmp s)
      · rw [broad_linear_weight_smul]
        exact ampLp_smul _ (hAmp s)
    exact ⟨fun s _ => amplitude_smul _ (hValid s), fun s _ m => (hWeighted m).1 s,
      (hContinuous.const_smul Complex.I).congr fun s _ => ampLp_smul _ (hValid s),
      fun m => (hWeighted m).2⟩
  · intro _ _ x z
    simp only [pair_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add]
    have e := pair_conj z.1 (weightAmp w x.1)
    rw [pair_move_weight] at e
    simpa only [Complex.conj_re] using congrArg Complex.re e

/-- The real radial form of the imaginary multiplier vanishes. -/
theorem high_reading_radial (c : Constants) {w : Space3 → ℝ} (_hw : Measurable w)
    {K : ℝ} (_hK : 0 ≤ K) (_hW : ∀ k, |w k| ≤ K * (c.hbar * ‖k‖))
    (_hSupp : ∃ M : ℝ, ∀ k, w k ≠ 0 → ‖k‖ ≤ M) (x : ValidAmp) :
    (pairAmp x.val (Complex.I • weightAmp w x.val)).re = 0 := by
  have e := pair_conj x.1 (weightAmp w x.1)
  rw [pair_move_weight] at e
  have h := congrArg Complex.im e
  rw [Complex.conj_im] at h
  rw [pair_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul]
  linarith

end QG.Scalar.Fields
