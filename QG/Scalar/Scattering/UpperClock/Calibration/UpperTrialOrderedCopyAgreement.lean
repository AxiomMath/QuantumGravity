import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedCutAgreement

/-! Cut agreement for the exact measured slack polynomial and the
three middle rows on each lower edge. -/

noncomputable section
open Set QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion
open private trialOrderedRead_commutesProjection from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft
open private trialOrderedAbsLength trialOrderedAbsSine trialOrderedAbsCosine
  trialOrderedAbsDefect trialOrderedAbsSubtraction trialOrderedLengthBound_nonneg
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (q r h a : ℝ)
    (p : ℝ[X]) (bias gamma beta : ℝ)

local notation "J" => trialOrderedRead x F j q r h (trialOrderedSineSymbol a) 1
local notation "K" => trialOrderedRead x F j q r h (trialOrderedCosineSymbol a) 1
local notation "U" => trialOrderedRead x F j q r h (trialOrderedDefectSymbol a h) 1
local notation "C" => trialOrderedRead x F j q r h (trialOrderedLengthSymbol a h) (trialOrderedLengthBound h a)
local notation "V" => trialOrderedRead x F j q r h (trialOrderedSubtractionSymbol a) 1

set_option maxHeartbeats 1400000 in
/-- Every intermediate cut in a copy cancels on an incoming free test
with enough headroom for two slack powers and the larger middle price. -/
theorem trialOrderedPhysicalCopy_cutAgreement (ha : 0 < a) (hr : 0 < r)
    {M M' E₀ E₀' Eν Eν' : Op x.H} {cap m e : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (hM : TrialCutAgreement x.F.energy M M' cap m)
    (hE₀ : TrialCutAgreement x.F.energy E₀ E₀' cap e)
    (hEν : TrialCutAgreement x.F.energy Eν Eν' cap e)
    (hM' : TrialTransferUp x.F.energy M' m)
    (hE₀' : TrialTransferUp x.F.energy E₀' e)
    (hEν' : TrialTransferUp x.F.energy Eν' e) :
    TrialCutAgreement x.F.energy
      (trialOrderedPhysicalCopy x F j q r h a p bias gamma beta M E₀ Eν)
      (trialOrderedPhysicalCopy x F j q r h a p bias gamma beta M' E₀' Eν') cap
      (2*((p.natDegree : ℝ)*m) + max m e) := by
  let S := x.F.energy
  let w := (p.natDegree : ℝ)*m
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hm
  have hDiag {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
      (bound : ∀ n (k : Shell n),
        |f ((trialOrderedMeasurement (c := c) F j q r h).value n k)| ≤ B) :
      TrialTransferUp S (trialOrderedRead x F j q r h f B) 0 :=
    TrialTransferUp.of_commutes fun t =>
      trialOrderedRead_commutesProjection x F j q r h hf hB bound (Iic t) measurableSet_Iic
  have hJ := hDiag (trialOrderedSineSymbol_measurable a) zero_le_one (fun _ _ => trialOrderedAbsSine a _)
  have hK := hDiag (trialOrderedCosineSymbol_measurable a) zero_le_one (fun _ _ => trialOrderedAbsCosine a _)
  have hU := hDiag (trialOrderedDefectSymbol_measurable a h) zero_le_one (fun _ _ => trialOrderedAbsDefect h a _)
  have hV := hDiag (trialOrderedSubtractionSymbol_measurable a) zero_le_one
    (fun _ _ => trialOrderedAbsSubtraction a _)
  have hC := hDiag (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha)
    (trialOrderedAbsLength F j q r h a ha hr)
  have hL := hM.add (TrialCutAgreement.eq_refl C cap m)
  have hL' := hM'.add (hC.mono hm)
  have hP := hL.aeval hm hL' p
  have hP' := hL'.aeval hm p
  have hW : TrialCutAgreement S (trialOrderedPhysicalGate x F j q r h a p M)
      (trialOrderedPhysicalGate x F j q r h a p M') cap w := by
    have ht := (((TrialCutAgreement.eq_refl K cap 0).mul (TrialCutAgreement.eq_refl U cap 0)
        le_rfl hU).mul hP (by norm_num) hP').mul (TrialCutAgreement.eq_refl U cap 0)
        (by simpa only [add_zero] using hw) hU
    have ht' := ht.mul (TrialCutAgreement.eq_refl K cap 0)
        (by simpa only [add_zero, zero_add] using hw) hK
    have ht'' : TrialCutAgreement S
        (K * U * Polynomial.aeval (M + C) p * U * K)
        (K * U * Polynomial.aeval (M' + C) p * U * K) cap w := by
      simpa only [add_zero, zero_add, w] using ht'
    simpa only [trialOrderedPhysicalGate, trialOrderedPhysicalSlack,
      QG.Scalar.Fields.movingOrderedWait_slack, QG.Scalar.Fields.movingOrderedWait_slackGate] using (TrialCutAgreement.eq_refl (J^2) cap w).add ht''
  have hW' : TrialTransferUp S (trialOrderedPhysicalGate x F j q r h a p M') w := by
    have ht := (((hK.mul hU).mul hP').mul hU).mul hK
    exact ((hJ.pow 2).mono (by simp [hw])).add (by
      simpa only [add_zero, zero_add, w, trialOrderedPhysicalGate, trialOrderedPhysicalSlack,
        QG.Scalar.Fields.movingOrderedWait_slack, QG.Scalar.Fields.movingOrderedWait_slackGate] using ht)
  let W := trialOrderedPhysicalGate x F j q r h a p M
  let W' := trialOrderedPhysicalGate x F j q r h a p M'
  have hD : TrialCutAgreement S (1-W) (1-W') cap w :=
    (TrialCutAgreement.eq_refl 1 cap w).sub hW
  have hD' := hW'.one_sub hw
  let k := max m e
  have hk : 0 ≤ k := hm.trans (le_max_left _ _)
  have hv' : TrialTransferUp S (V*Eν'*V) e := by
    simpa only [add_zero, zero_add] using (hV.mul hEν').mul hV
  have hv : TrialCutAgreement S (V*Eν*V) (V*Eν'*V) cap e := by
    simpa only [add_zero, zero_add] using
      (((TrialCutAgreement.eq_refl V cap 0).mul hEν le_rfl hEν').mul
        (TrialCutAgreement.eq_refl V cap 0) (by simpa only [add_zero] using he) hV)
  have hc := ((hM.smulReal bias).mono (le_max_left m e)).sub
    ((hE₀.smulReal beta).mono (le_max_right m e)) |>.sub (hv.mono (le_max_right m e))
  have hc' := ((hM'.smulReal bias).mono (le_max_left m e)).sub
    ((hE₀'.smulReal beta).mono (le_max_right m e)) |>.sub (hv'.mono (le_max_right m e))
  have hcor := (((hD.mul hM hw hM').mul hD (add_nonneg hm hw) hD').smulReal gamma).mono
    (show w+(m+w) ≤ 2*w+k by linarith [le_max_left m e])
  have hmid := ((hW.mul hc hw hc').mul hW (add_nonneg hk hw) hW').mono
    (show w+(k+w) ≤ 2*w+k by linarith)
  have hmass := hM.mono (show m ≤ 2*w+k by linarith [le_max_left m e])
  exact (hmass.sub hcor).add hmid

end QG.Scalar.Scattering
