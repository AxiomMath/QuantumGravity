import QG.Scalar.Fields.Newton.Activation.HighOrderedRead
import QG.Scalar.Fields.Newton.Activation.HighSelectedExterior
import QG.Scalar.Fields.Newton.Activation.HighPolynomialStage
import QG.Scalar.Dynamics.Einstein.ApertureFamily

/-! One window price for the four inputs to the signed physical row. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Scalar.Integration.RegisteredContinuation
open Canonical.CellRegion (scale)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newtonWindowCost)
open QG.Scalar.Dynamics.Einstein (selectedAperture)
open private high_near_radius_top from QG.Scalar.Fields.Newton.Spin.HighRawSelected
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Pay the scalar multipliers and the fixed-order slack polynomial together. -/
def highSignedScalarCost (C₀ a : ℝ) (bits : ℕ → ℕ) (j p : ℕ) : ℝ :=
  |1 - 3 * Real.exp (-(j : ℝ))| + |trialOrderedBiasCorrection j| + |trialOrderedDamping j| +
    |trialOrderedGuard a j| + ((j : ℝ) + 1) +
    highPolynomialPrice C₀ (fun t => Real.smoothTransition (trialOrderedHeight (bits j) * t / a^3 - 1)) p

/-- Both tolerances are fixed before the design. The angular derivatives
can depend on the installed tolerance at every order, so the maximum
uses the full reading cost on each profile. -/
def highApertureRate (c : Constants) (C₀ : ℝ) (ℓ : ℕ → ℝ) (a : ℝ) (bits : ℕ → ℕ)
    (old : ℕ → ℝ) (j : ℕ) : ℝ :=
  max (highStageRate old (highExteriorCost c a) j)
    (highStageRate old (highProfileExteriorCost c a
      (selectedAperture c a (fun k => bits k) ℓ C₀)) j)

/-- One schedule pays each of the raw, ordered, exterior and scalar costs. -/
def highSignedRate (c : Constants) (C₀ : ℝ) (ℓ : ℕ → ℝ) (a : ℝ) (bits : ℕ → ℕ)
    (old : ℕ → ℝ) (j : ℕ) : ℝ :=
  max (max (highStageRate old (highRawCost c a bits ℓ) j)
      (highStageRate old (highOrderedReadCost c a bits) j))
    (max (highApertureRate c C₀ ℓ a bits old j)
      (highStageRate old (highSignedScalarCost C₀ a bits) j))

variable {c : Constants} {C₀ a : ℝ} {ℓ : ℕ → ℝ} {bits : ℕ → ℕ}
  {old rate : ℕ → ℝ} {j : ℕ}

theorem high_signed_rate_raw (h : highSignedRate c C₀ ℓ a bits old j ≤ |rate j|) :
    highStageRate old (highRawCost c a bits ℓ) j ≤ |rate j| :=
  (le_max_left _ _).trans ((le_max_left _ _).trans h)

theorem high_signed_rate_ordered (h : highSignedRate c C₀ ℓ a bits old j ≤ |rate j|) :
    highStageRate old (highOrderedReadCost c a bits) j ≤ |rate j| :=
  (le_max_right _ _).trans ((le_max_left _ _).trans h)

theorem high_signed_rate_aperture (h : highSignedRate c C₀ ℓ a bits old j ≤ |rate j|) :
    highApertureRate c C₀ ℓ a bits old j ≤ |rate j| :=
  (le_max_left _ _).trans ((le_max_right _ _).trans h)

theorem high_signed_rate_exterior (h : highSignedRate c C₀ ℓ a bits old j ≤ |rate j|) :
    highStageRate old (highExteriorCost c a) j ≤ |rate j| :=
  (le_max_left _ _).trans (high_signed_rate_aperture h)

theorem high_signed_rate_scalar (h : highSignedRate c C₀ ℓ a bits old j ≤ |rate j|) :
    highStageRate old (highSignedScalarCost C₀ a bits) j ≤ |rate j| :=
  (le_max_right _ _).trans ((le_max_right _ _).trans h)

private theorem high_signed_scalar_bounds (C₀ a : ℝ) (bits : ℕ → ℕ) (j p : ℕ) :
    let C := highSignedScalarCost C₀ a bits j p
    |1 - 3 * Real.exp (-(j : ℝ))| ≤ C ∧
      |trialOrderedBiasCorrection j| ≤ C ∧ |trialOrderedDamping j| ≤ C ∧
      |trialOrderedGuard a j| ≤ C ∧ (j : ℝ) + 1 ≤ C ∧
      |highPolynomialPrice C₀ (fun t => Real.smoothTransition
        (trialOrderedHeight (bits j) * t / a^3 - 1)) p| ≤ C := by
  let g : ℝ → ℝ := fun t => Real.smoothTransition (trialOrderedHeight (bits j) * t / a^3 - 1)
  have hPoly : 0 ≤ highPolynomialPrice C₀ g p := zero_le_two.trans (highPolynomialPrice_two C₀ g p)
  have hStage : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  dsimp only [highSignedScalarCost]
  rw [show |highPolynomialPrice C₀ (fun t => Real.smoothTransition
      (trialOrderedHeight (bits j) * t / a^3 - 1)) p| = highPolynomialPrice C₀ g p from
    abs_of_nonneg hPoly]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hPoly, abs_nonneg (1 - 3 * Real.exp (-(j : ℝ))),
      abs_nonneg (trialOrderedBiasCorrection j), abs_nonneg (trialOrderedDamping j),
      abs_nonneg (trialOrderedGuard a j), hStage]

/-- All scalar factors of a near shell, including the slack price at
each fixed order, grow subpower in the logarithm of the outer scale. -/
theorem high_signed_prices {E : QG.Scalar.Integration.ScheduleInputs} {W : Windows} {cost : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) W first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ a bits old j ≤ |rate j|)
    {L : ℕ → ℝ} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale W (L n) (i n)) :
    let j (n : ℕ) := W.stage (scale (i n))
    subpower atTop (Real.log ∘ L) (fun n => 1 - 3 * Real.exp (-(j n : ℝ))) 0 ∧
    subpower atTop (Real.log ∘ L) (fun n => trialOrderedBiasCorrection (j n)) 0 ∧
    subpower atTop (Real.log ∘ L) (fun n => trialOrderedDamping (j n)) 0 ∧
    subpower atTop (Real.log ∘ L) (fun n => trialOrderedGuard a (j n)) 0 ∧
    subpower atTop (Real.log ∘ L) (fun n => scale (i n) / L n) 0 ∧
    ∀ k, subpower atTop (Real.log ∘ L) (fun n => highPolynomialPrice C₀
      (fun t => Real.smoothTransition (trialOrderedHeight (bits (j n)) * t / a^3 - 1)) k) 0 := by
  intro j
  have hRadius := high_near_radius_top hL hNear
  have hCost (p : ℕ) :
      subpower atTop (Real.log ∘ L) (fun n => highSignedScalarCost C₀ a bits (j n) p) 0 :=
    high_stage_price windows (hRate.mono fun _ h => high_signed_rate_scalar h) hL hRadius
      (hNear.mono fun _ h => h.band.2) p
  have hPay {f : ℕ → ℝ} {p : ℕ}
      (hf : ∀ᶠ n in atTop, |f n| ≤ highSignedScalarCost C₀ a bits (j n) p) :
      subpower atTop (Real.log ∘ L) f 0 := by
    intro ξ hξ
    filter_upwards [hf, hCost p ξ hξ] with n hn hp
    exact hn.trans ((le_abs_self _).trans hp)
  have hBounds (n p : ℕ) := high_signed_scalar_bounds C₀ a bits (j n) p
  refine ⟨hPay (.of_forall fun n => (hBounds n 0).1),
    hPay (.of_forall fun n => (hBounds n 0).2.1),
    hPay (.of_forall fun n => (hBounds n 0).2.2.1),
    hPay (.of_forall fun n => (hBounds n 0).2.2.2.1),
    hPay (p := 0) ?_, fun k => hPay (.of_forall fun n => (hBounds n k).2.2.2.2.2)⟩
  filter_upwards [hNear, hL.eventually_gt_atTop 0] with n hn hPos
  have hScale : 0 ≤ scale (i n) := by unfold scale; positivity
  rw [abs_of_nonneg (div_nonneg hScale hPos.le)]
  exact ((div_le_iff₀ hPos).mpr hn.upper).trans (hBounds n 0).2.2.2.2.1

end QG.Scalar.Fields
