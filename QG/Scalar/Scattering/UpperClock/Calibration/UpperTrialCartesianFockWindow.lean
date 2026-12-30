import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockFree
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSeriesWindow
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularWindowFree

/-! Keep the measured count switch at both ends of the actual Cartesian
kernel while passing to the free limit and the adjoint. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries

variable {c : Constants} (x : Realized c)
variable {V : Set Space3} (hV : MeasurableSet V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

local notation "T" => trialCartesianFockSeries x.F hV c hR hmK hC hK hr hB
local notation "W" => trialAnnularCountWindow x.F hV f r

/-- Both smooth count factors act on their original measured occupations. -/
def trialWindowedCartesianFockSeries (t : ℝ) : Op x.H :=
  W * T t * W

include hf in
theorem trialWindowedCartesianFockSeries_norm_le (t : ℝ) :
    ‖trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB f t‖ ≤
      trialAnnularRowPrice B (m+2) (n+2) (trialCartesianSpinPrice m n R C) := by
  have hw := trialAnnularCountWindow_norm_le x.F hV f r hf
  calc
    _ ≤ ‖W * T t‖ * ‖W‖ := norm_mul_le _ _
    _ ≤ (‖W‖ * ‖T t‖) * ‖W‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖T t‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) hw (norm_nonneg _) (by positivity)
    _ ≤ _ := by simpa only [one_mul, mul_one] using
      trialCartesianFockSeries_norm_le x.F hV c hR hmK hC hK hr hB t

include hf in
theorem trialWindowedCartesianFockSeries_hasSum (hSupport : ∀ y, B < y → f y = 0)
    (t : ℝ) (v : x.H.E) :
    HasSum (fun z : ℕ × ℕ =>
      (f (((z.1+(m+2) : ℕ) : ℝ) / r^2) : ℂ) • ((f (((z.1+(n+2) : ℕ) : ℝ) / r^2) : ℂ) •
        trialAnnularFockSlice x.F hV (m+2) (n+2) z.1 z.2 r
          (trialCartesianAnnularRow hV c hR hmK hC hK t z.1 z.2) v))
      (trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB f t v) :=
  trialAnnularSeries_window_hasSum x.F hV (m+2) (n+2) hr hB
    (trialCartesianSpinPrice_nonneg m n R C)
    (trialCartesianAnnularRow hV c hR hmK hC hK t)
    (trialCartesianAnnularRow_bound hV c hR hmK hC hK t) f hf hSupport v

include hf in
theorem trialWindowedCartesianFockSeries_adjoint
    (hmJ : ∀ d e, Measurable (trialReverseSpinKernel K d e))
    (hCJ : ∀ d e z, ‖trialReverseSpinKernel K d e z‖ ≤ C)
    (hJ : ∀ d e {z}, trialReverseSpinKernel K d e z ≠ 0 →
      (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R)) :
    (trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB f 0).adjoint =
      trialWindowedCartesianFockSeries x hV hR hmJ hCJ hJ hr hB f 0 := by
  unfold trialWindowedCartesianFockSeries
  rw [show (W * T 0 * W).adjoint = (W).adjoint * (T 0).adjoint * (W).adjoint by
    change (((W).comp (T 0)).comp W).adjoint = ((W).adjoint.comp (T 0).adjoint).comp (W).adjoint
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]]
  rw [(trialAnnularCountWindow_selfAdjoint x.F hV f r hf).adjoint_eq,
    trialCartesianFockSeries_adjoint x.F hV c hR hmK hC hK hr hB hmJ hCJ hJ]

include hf in
theorem trialWindowedCartesianFockSeries_decayOnFree (ϑ : Cutoff) (v : x.H.E) :
    Tendsto (fun t => trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB f 0 (x.F.free t v))
      (cocompact ℝ) (𝓝 0) :=
  trialAnnularCountWindow_decayOnFree x.F hV f r hf (T 0)
    (trialCartesianFockSeries_decayOnFree x hV hR hmK hC hK hr hB ϑ) v

end QG.Scalar.Scattering
