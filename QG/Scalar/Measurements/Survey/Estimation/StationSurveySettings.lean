import QG.Canonical.Gate
import QG.ScalarModel.Newton

/-! Common positive settings for the three calibration tests and the signed tensor gain. -/

open Filter Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}

theorem stationSurveySettings (measured : MeasuredG w c.G)
    (signed : Canonical.signedTensor w) {p q f : Test} {e : TT}
    (hd : calibrationData p q f e) :
    ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ y in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      let a := y.1
      let t := y.2
      0 < a ∧ 0 < t ∧ ∀ᶠ L in atTop, 0 < L ∧
        (∀ i j,
          let z := (a*fairSign i) • momentumPulse p
          let z' := (a*fairSign j) • momentumPulse q
          phaseMargin w L t (z+z') (momentumPulse q) ∧ phaseMargin w L t z' (momentumPulse q)) ∧
        phaseMargin w L t (a • configPulse f) ((-e,0),0) ∧
        |weighed w p a L - c.G| < ε ∧ |timedScalar w p q a t L - c.G| < ε ∧
        |timedTensor w f e a t L - c.G| < ε ∧ 0 < tensorContrast w f e a t L ∧
        |2*tensorContrast w f e a t L/(a^2*t*forcePair f e) - c.kappa| < ε ∧
        ∀ i j, ∀ z ∈ [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
            fairSign i • momentumPulse p + fairSign j • momentumPulse q],
          let v := launch w (a • z) L
          v ∈ x.D.energy.operator.domain ∧ rawMean x.D.energy v ≤ B*L*a^2 := by
  obtain ⟨B, hB, hMeasured⟩ := measured.2.2 p q f e hd
  obtain ⟨D, _, hSigned⟩ := signed p q f e hd
  refine ⟨B, hB, ?_⟩
  intro ε hε
  have hPositive : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := eventually_mem_nhdsWithin
  have hSmall (K : ℝ) : ∀ᶠ y : ℝ × ℝ in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      K * (y.1^2 + y.2^2) < ε := by
    let cost (y : ℝ × ℝ) := K * (y.1^2 + y.2^2)
    have hContinuous : Continuous cost := by unfold cost; fun_prop
    have hAtZero : cost (0,0) < ε := by simpa [cost] using hε
    have hNear : ∀ᶠ y in 𝓝 ((0,0) : ℝ × ℝ), cost y < ε :=
      hContinuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds hAtZero)
    apply hNear.filter_mono
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  filter_upwards [hPositive.prod_mk hPositive, hMeasured, hSigned, hSmall B, hSmall D]
    with y hy hTrials hGain hSmallB hSmallD
  refine ⟨hy.1, hy.2, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), hTrials, hGain] with L hL hTrial hContrast
  obtain ⟨hScalarMargins, hTensorMargin, hWeighed, hTimed, hBills⟩ := hTrial
  obtain ⟨hSign, hGainError⟩ := hContrast
  have hWeighedSmall : |weighed w p y.1 L - c.G| < ε :=
    hWeighed.trans_lt ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg y.2)) hB.le).trans_lt hSmallB)
  have hTimedSmall := hTimed.trans_lt hSmallB
  refine ⟨hL, hScalarMargins, hTensorMargin, hWeighedSmall, ?_, ?_, hSign,
    hGainError.trans_lt hSmallD, hBills⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hTimedSmall
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt hTimedSmall

end QG.Scalar.Measurements.Stations
