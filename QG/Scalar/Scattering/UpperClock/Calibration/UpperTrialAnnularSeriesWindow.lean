import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSeries
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCountWindow

/-! The two physical count switches bound the full annular Wick sum.
The auxiliary unchanged-count truncation drops out of each coefficient. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel
open private annularCutSlice_support annularCutSlice_norm_bound annularRowPrice_nonneg
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSeries

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V) (o i : ℕ) {r B C : ℝ}
variable (hr : 1 ≤ r) (hB : 0 ≤ B) (hC : 0 ≤ C)
variable (T : TrialAnnularRowFamily V o i) (hT : ∀ s d, ‖T s d‖ ≤ C)
variable (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1)

include hf in
theorem trialAnnularSeries_window_hasSum
    (hSupport : ∀ x, B < x → f x = 0) (v : H.E) :
    HasSum (fun z : ℕ × ℕ =>
      (f (((z.1+o : ℕ) : ℝ) / r^2) : ℂ) • ((f (((z.1+i : ℕ) : ℝ) / r^2) : ℂ) •
        trialAnnularFockSlice F hV o i z.1 z.2 r (T z.1 z.2) v))
      (trialAnnularCountWindow F hV f r (trialAnnularSeries F hV o i hr hB hC T hT
        (trialAnnularCountWindow F hV f r v))) := by
  have hSum := trialAnnularCountWindow_sum F hV f r hf o i
    (trialAnnularCutSlice F hV o i B r T) (annularRowPrice_nonneg B o i hC)
    (annularCutSlice_support F hV o i B r T)
    (annularCutSlice_norm_bound F hV o i hr hB T hT) v
  refine hSum.congr_fun fun z => ?_
  by_cases hz : (z.1 : ℝ) ≤ B * r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz]
  · have hR : 0 < r ^ 2 := by positivity
    have hout : B < ((z.1+o : ℕ) : ℝ) / r^2 := by
      rw [lt_div_iff₀ hR, Nat.cast_add]
      exact (lt_of_not_ge hz).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg o))
    simp only [hSupport _ hout, Complex.ofReal_zero, zero_smul]

end QG.Scalar.Scattering
