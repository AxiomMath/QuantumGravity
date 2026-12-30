import QG.Scalar.Fields.Energy.Traces.RegularForm

/-! A uniform rounded selector-price bound for the installed compression. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open Boson Fields

set_option autoImplicit false

/-- The rounded price is controlled by the residual and fitted square sums
with one constant for all compressions, guards and schedules. -/
theorem exists_uniformRoundedPrice : ∃ K : ℝ, 0 < K ∧
    ∀ {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
      (d : Canonical.BH.Compression x J s) (S : Sectors x.H) (_hF : x.F = S.fock c.hbar)
      (_hI : GuardInput S d.guard d.P d.G) (_hw : d.guard.w = selectorWeight) (v : x.H.E),
      let A := d.guard.a
      let T := d.G * d.guard.guardOp * d.P
      roundedPriceMoment A (d.P v) ≤ ENNReal.ofReal K *
        ((∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual d.P T) v‖ ^ 2)) +
          ∑' j, ENNReal.ofReal (‖fittedColumn d.windows j (T v)‖ ^ 2)) := by
  obtain ⟨κ, hκ, hfit⟩ := fittedColumn_price_integral_le_selector
  let K := max 1 (2 * κ⁻¹)
  refine ⟨K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro c x J s d S hF hI hw v
  let A := d.guard.a
  let T := d.G * d.guard.guardOp * d.P
  let R := ∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual d.P T) v‖ ^ 2)
  let F := ∑' j, ENNReal.ofReal (‖fittedColumn d.windows j (T v)‖ ^ 2)
  change roundedPriceMoment A (d.P v) ≤ ENNReal.ofReal K * (R + F)
  have hRounded : A = (roundedObservable c).spectral S := hI.rounded
  have hA : A.nonnegative := by
    rw [hRounded]
    exact roundedSpectrum_nonnegative c S
  have hFree : fittedPriceMoment x (T v) ≤ ENNReal.ofReal κ⁻¹ * F := by
    have hHigh := (hI.free_support S hF v).mono fun _ he => d.guard.high.2.1.trans he
    calc
      _ = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * fittedPriceMoment x (T v)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le), inv_mul_cancel₀ hκ.ne',
          ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfit d.guard hw d.windows (T v) hHigh) (by positivity)
  have hFit : roundedPriceMoment A (T v) ≤ 2 * fittedPriceMoment x (T v) := by
    rw [hRounded]
    exact (rounded_free_price_comparison S hF (T v)).2
  have hSum : roundedPriceMoment A (d.P v) =
      roundedPriceMoment A (roundedResidual d.P T v) + roundedPriceMoment A (T v) := by
    unfold roundedPriceMoment
    rw [roundedResidual_law_add A d.P T hI.first.1 hI.first.2.1 hI.square_le
      (fun E hE => (hI.events E hE).1) (fun E hE => (hI.events E hE).2) v,
      lintegral_add_measure]
  calc
    _ = _ := hSum
    _ ≤ R + 2 * (ENNReal.ofReal κ⁻¹ * F) := add_le_add
      (roundedResidual_price_le A hA d.P T v)
      (hFit.trans (mul_le_mul_of_nonneg_left hFree (by positivity)))
    _ = ENNReal.ofReal 1 * R + ENNReal.ofReal (2 * κ⁻¹) * F := by
      rw [ENNReal.ofReal_one, one_mul, ← mul_assoc,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (by positivity))
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (by positivity))

end QG.Scalar.Integration.RegisteredClockBlocks
