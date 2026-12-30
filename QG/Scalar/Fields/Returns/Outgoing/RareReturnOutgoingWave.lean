import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingCentre
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Canonical.Returns

/-! The canonical return wave supplies the energy-weighted ordinary displacement labels. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Geometry (weighted_amplitude_of_X)

private theorem outgoing_energy_label_near (c : Constants) (m : ℕ) (k : Space3)
    (hk : ‖k‖ ≤ 1) : (c.hbar * ‖k‖) * labelWeight m k ≤ c.hbar * (2 : ℝ) ^ (m + 1) := by
  have hRadial : ‖k‖ * (1 + ‖k‖ ^ (-3 / 4 : ℝ)) ≤ 2 := by
    by_cases hZero : ‖k‖ = 0
    · simp [hZero]
    have hPos : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
    have hPower : ‖k‖ * ‖k‖ ^ (-3 / 4 : ℝ) = ‖k‖ ^ (1 / 4 : ℝ) := by
      calc
        _ = ‖k‖ ^ (1 : ℝ) * ‖k‖ ^ (-3 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hPos]; norm_num
    rw [mul_add, mul_one, hPower]
    linarith [Real.rpow_le_one (norm_nonneg k) hk (show 0 ≤ (1 / 4 : ℝ) by norm_num)]
  have hPolynomial : (1 + ‖k‖) ^ m ≤ (2 : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ = c.hbar * ((1 + ‖k‖) ^ m * (‖k‖ * (1 + ‖k‖ ^ (-3 / 4 : ℝ)))) := by
      unfold labelWeight
      ring
    _ ≤ c.hbar * ((2 : ℝ) ^ m * 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hPolynomial hRadial (by positivity) (by positivity)) c.quantum.le
    _ = _ := by rw [pow_succ]

private theorem outgoing_energy_label_far (c : Constants) (m : ℕ) (k : Space3)
    (hk : 1 ≤ ‖k‖) : (c.hbar * ‖k‖) * labelWeight m k ≤
      (Real.sqrt c.hbar * (2 : ℝ) ^ (m + 1)) * bracket k ^ (m + 1) *
        Real.sqrt (c.hbar * ‖k‖) := by
  have hBracketOne : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hBracketNorm : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
  have hRoot : Real.sqrt (c.hbar * ‖k‖) ≤ Real.sqrt c.hbar * bracket k := by
    rw [Real.sqrt_mul c.quantum.le]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (‖k‖ - 1 / 2)]
  have hPolynomial : (1 + ‖k‖) ^ m ≤ (2 * bracket k) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hInverse : ‖k‖ ^ (-3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  calc
    _ = Real.sqrt (c.hbar * ‖k‖) * Real.sqrt (c.hbar * ‖k‖) *
          ((1 + ‖k‖) ^ m * (1 + ‖k‖ ^ (-3 / 4 : ℝ))) := by
      rw [Real.mul_self_sqrt (mul_nonneg c.quantum.le (norm_nonneg _)), labelWeight]
    _ ≤ Real.sqrt (c.hbar * ‖k‖) * (Real.sqrt c.hbar * bracket k) *
          ((2 * bracket k) ^ m * 2) := by
      gcongr
      linarith
    _ = _ := by simp only [mul_pow, pow_succ]; ring

private theorem outgoing_energy_weight_amplitude (c : Constants) {r : Amp}
    (hr : Amplitude r) (hs : SmoothEnergy (toEnergy c r)) (m : ℕ) {w : Space3 → ℝ}
    (hw : Measurable w) (hW : ∀ k, |w k| ≤ (c.hbar * ‖k‖) * labelWeight m k) :
    Amplitude (weightAmp w r) := by
  let u (k : Space3) := if ‖k‖ ≤ 1 then w k else 0
  let v (k : Space3) := if ‖k‖ ≤ 1 then 0 else w k / Real.sqrt (c.hbar * ‖k‖)
  have hCut : MeasurableSet {k : Space3 | ‖k‖ ≤ 1} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hu : Measurable u := Measurable.ite hCut hw measurable_const
  have hv : Measurable v := Measurable.ite hCut measurable_const (hw.div (by fun_prop))
  have hZero : X 0 r := by
    have hEq : xWeight 0 r = r := by
      funext k
      change bracket k ^ (0 : ℕ) • r k = r k
      rw [pow_zero, one_smul]
    rwa [X, hEq]
  have huAmp := (weighted_amplitude_of_X hZero hu (B := c.hbar * (2 : ℝ) ^ (m + 1))
    (fun k => by
      simp only [pow_zero, mul_one, u]
      split_ifs with hk
      · exact (hW k).trans (outgoing_energy_label_near c m k hk)
      · simp only [abs_zero]
        positivity [c.quantum])).1
  have hPositive (k : Space3) (hk : ¬ ‖k‖ ≤ 1) : 0 < Real.sqrt (c.hbar * ‖k‖) :=
    Real.sqrt_pos.2 (mul_pos c.quantum (zero_lt_one.trans (lt_of_not_ge hk)))
  have hvAmp := (weighted_amplitude_of_X (hs (m + 1)) hv
    (B := Real.sqrt c.hbar * (2 : ℝ) ^ (m + 1)) (fun k => by
      dsimp only [v]
      split_ifs with hk
      · rw [abs_zero]
        unfold bracket
        positivity
      · rw [abs_div, abs_of_pos (hPositive k hk), div_le_iff₀ (hPositive k hk)]
        exact (hW k).trans (outgoing_energy_label_far c m k (le_of_not_ge hk)))).1
  have hDecompose : weightAmp w r = weightedAmp r u + weightedAmp (toEnergy c r) v := by
    funext k
    change w k • r k = u k • r k + v k • (Real.sqrt (c.hbar * ‖k‖) • r k)
    by_cases hk : ‖k‖ ≤ 1
    · simp [u, v, hk]
    · simp only [u, v, ite_eq_right hk, zero_smul, zero_add, smul_smul,
        div_mul_cancel₀ _ (hPositive k hk).ne']
  rw [hDecompose]
  exact amplitude_add huAmp hvAmp

end QG.Scalar.Fields
