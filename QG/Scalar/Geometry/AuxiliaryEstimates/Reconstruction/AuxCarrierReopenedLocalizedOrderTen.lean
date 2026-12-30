import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMean

/-! Order-ten divided velocity data for the localized signed continuation. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_of_carrier_zero from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMean

/-- On the zero harmonic the divided order-ten weight is bounded by the
ordinary spatial order-nine weight, uniformly for a rescaling of size at most one. -/
theorem eLpNorm_reopened_rescaled_divided_mean_le (Q : ℝ) {ε : ℝ} (hε : |ε| ≤ 1)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderRescaledMode ε 5 (carrierDividedMode Q (carrierMeanMode f)))
      2 phaseFrequencyMeasure ≤ eLpNorm (weightedMode 9 f 0) 2 volume := by
  let F := cylinderRescaledMode ε 5 (carrierDividedMode Q (carrierMeanMode f))
  have hF : Measurable F := cylinderRescaledMode_measurable ε 5
    (carrierDividedMode_measurable Q (carrierMeanMode_measurable hf))
  have hF₀ : ∀ p, p.1 ≠ 0 → F p = 0 := by
    intro p hp
    simp [F, cylinderRescaledMode, carrierDividedMode, carrierMeanMode, hp]
  rw [eLpNorm_of_carrier_zero hF hF₀]
  apply eLpNorm_mono (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  intro k
  change ‖F (0, k)‖ ≤ ‖weightedMode 9 f 0 k‖
  have hb : 0 < ScalarModel.bracket k := QG.Geometry.bracket_pos _
  have hε₂ : ε ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg ε) hε 2
  have hs : 1 + ε ^ 2 * ‖k‖ ^ 2 ≤ ScalarModel.bracket k ^ 2 := by
    rw [show ScalarModel.bracket k ^ 2 = 1 + ‖k‖ ^ 2 from QG.Geometry.bracket_sq k]
    nlinarith only [mul_le_mul_of_nonneg_right hε₂ (sq_nonneg ‖k‖)]
  have hw : (1 + ε ^ 2 * ‖k‖ ^ 2) ^ 5 / ScalarModel.bracket k ≤ ScalarModel.bracket k ^ 9 := by
    apply (div_le_iff₀ hb).mpr
    calc
      _ ≤ (ScalarModel.bracket k ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) hs 5
      _ = ScalarModel.bracket k ^ 9 * ScalarModel.bracket k := by ring
  have hSrc : F (0, k) =
      (((1 + ε ^ 2 * ‖k‖ ^ 2) ^ 5 / ScalarModel.bracket k : ℝ) : ℂ) * f 0 k := by
    have hsf : shiftedFrequency Q 0 k = k := by simp [shiftedFrequency]
    simp [F, cylinderRescaledMode, carrierDividedMode, carrierMeanMode, hsf, div_eq_mul_inv, mul_assoc]
  rw [hSrc, norm_weightedMode, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simpa [auxModeWeight] using mul_le_mul_of_nonneg_right hw (norm_nonneg (f 0 k))

/-- The actual localized time rate and its homogeneous sine increment use
only the order-nine price of the localized mean and the ordinary entrance budget. -/
theorem exists_reopenedLocalized_orderTen_divided_cut_rate_le {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ (o : Space3) (β : ContDiffBump o), β.rIn = rIn → β.rOut = rOut →
      ∀ {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
        {B W M : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W),
        W < ∞ → ∀ j : ReducedComponent, 0 < Q →
      let G := localCarrierMode (carrierBumpFourier β) (E.rate (0,j))
      eLpNorm (weightedMode 9 G 0) 2 volume ≤ M →
      ∃ g : CylinderL2,
        (⇑g =ᵐ[phaseFrequencyMeasure] fun p => G p.1 p.2) ∧
        (∀ θ x, evalMode Q (fun l ξ => g (l,ξ)) θ x =
          (β x : ℂ) * (d4 (carrierField (E.extension θ) j) 0 (τ,x) : ℂ)) ∧
        ∀ ε : ℝ, |ε| ≤ 1 → ∀ n : ℕ,
          let A := M + ENNReal.ofReal (2 / Q) * (K * W)
          carrierDividedRescaledNorm ε Q 5 (cylinderCut n g) ≤ A ∧
            ∀ s : ℝ, ‖cylinderCutRescaledWeight ε 5 n
              (cylinderCutWaveSine Q n s (cylinderCut n g))‖ₑ ≤
                  ENNReal.ofReal (1 + |s|) * A := by
  obtain ⟨K, hK, hSplit⟩ := exists_reopenedLocalized_divided_cut_rate_le hIn hOut
  refine ⟨K, hK, ?_⟩
  intro o β hβIn hβOut c Q t τ v Z a B W M E hW j hQ G hMean
  obtain ⟨g, hg, hRead, hDiv⟩ := hSplit o β hβIn hβOut E hW j hQ
  have hG : ∀ l, Measurable (G l) :=
    localCarrierMode_measurable (carrierBumpFourier β).continuous.measurable (E.rate_measurable (0,j))
  refine ⟨g, hg, hRead, fun ε hε n => ?_⟩
  have hRate := (hDiv ε hε 5 (by decide) n).trans
    (add_le_add ((eLpNorm_reopened_rescaled_divided_mean_le Q hε hG).trans hMean) le_rfl)
  exact ⟨hRate, fun s => (enorm_cylinderCutRescaledWeight_sine_le ε 5 n Q s
    (cylinderCut n g)).trans (mul_le_mul_right hRate _)⟩

/-- The divided nonzero harmonics cost at most a fixed quadratic weak-scale
price when the ordinary rate costs μ times a power of at most one half. -/
theorem eventually_reopened_nonzero_rate_quadratic {η : ℝ} (hη : η ≤ 1/2) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      ENNReal.ofReal (2 / Q) * ENNReal.ofReal (weakScale S * S ^ η) ≤
        2 * ENNReal.ofReal (weakScale S ^ 2) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with S hS hLog
  intro Q hSQ
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hQ : 0 < Q := hS₀.trans_le hSQ
  have hPow : S ^ (-(1 / 2) : ℝ) ≤ weakScale S := by
    unfold weakScale
    rw [show (-(1 / 2) : ℝ) = (-1 / 2 : ℝ) by ring]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hLog (by norm_num))
  have hBase : S ^ η / Q ≤ weakScale S := by
    apply (div_le_iff₀ hQ).mpr
    calc
      S ^ η ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS.le hη
      _ = S ^ (-(1 / 2) : ℝ) * S ^ (1 : ℝ) := by
        rw [← Real.rpow_add hS₀]
        congr 1
        norm_num
      _ = S ^ (-(1 / 2) : ℝ) * S := by rw [Real.rpow_one]
      _ ≤ weakScale S * Q := mul_le_mul hPow hSQ hS₀.le (weakScale_nonneg hS.le)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / Q),
    ← show ENNReal.ofReal 2 = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 2 * (weakScale S * (S ^ η / Q)) := by ring
    _ ≤ 2 * weakScale S ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hBase (weakScale_nonneg hS.le)) (by norm_num)

end QG.Scalar.Geometry.AuxiliaryPrice
