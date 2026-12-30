import QG.Scalar.Fields.Newton.Readings.HighPhasePrice
import QG.Scalar.Fields.Newton.Readings.HighPhaseReading

/-! Unit-ball derivative and low-frequency estimates for the quadratic phase readings. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem high_price_unit_of_jets {f : E → ℝ} {B K : ℝ}
    (hPair : NewtonKernelPair f)
    (hJets : ∀ z : E, ‖z‖ ≤ 1 → NewtonKernelJets 1 z f B B B)
    (hLow : ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 → ∀ {y v : Amp}, X 2 y →
      Amplitude (weightAmp newtonInverseFrequency y) →
      X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      NewtonLowSlope (newtonPoint y) (newtonPoint v) f (K * newtonLowPrice u y v)) :
    HighPhasePrice {z : E | ‖z‖ ≤ 1} f := by
  have hZero := hJets 0 (by simp)
  let C := max B K
  have hBC : B ≤ C := le_max_left _ _
  have hKC : K ≤ C := le_max_right _ _
  refine ⟨hPair, hZero.gradient.smooth, C, hZero.value.nonneg.trans hBC, ?_, ?_⟩
  · intro z hz
    have h := hJets z hz
    have hD : ‖fderiv ℝ (newtonGradient f) z‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_one] using h.gradient.bound 1 le_rfl
    exact ⟨(Real.norm_eq_abs (f z)).symm.trans_le (h.value.value.trans hBC),
      h.gradient.value.trans hBC, hD.trans hBC⟩
  · intro u hu y v hy hyW hv hSupport _
    exact (hLow hu hy hyW hv hSupport).mono
      (mul_le_mul_of_nonneg_right hKC (newton_low_price_nonneg u y v))

private theorem high_price_low_mono {u M : ℝ} (hM : 0 ≤ M) (hu : u ∈ Ioc (0 : ℝ) 1)
    (y v : Amp) :
    M * normAmp (weightAmp newtonInverseFrequency y) * u * normAmp v ≤
      M * newtonLowPrice u y v := by
  let W := normAmp (weightAmp newtonInverseFrequency y)
  calc
    _ ≤ M * (1 + W) * Real.sqrt u * normAmp v := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM)
        (Real.le_sqrt_self_iff.mpr hu.2) hu.1.le
        (mul_nonneg hM (add_nonneg zero_le_one (Real.sqrt_nonneg _)))
    _ = _ := by unfold newtonLowPrice W; ring

/-- The bounded multiplier reading has a common strong and low-frequency price on the unit ball. -/
theorem high_price_reading {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    HighPhasePrice {z : E | ‖z‖ ≤ 1} (newtonStrongReading hL hr hκ hw hW) := by
  obtain ⟨D, _, jets⟩ := high_phase_reading_jets
  have hM : 0 ≤ 2 * (L / r * κ) := mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hL.le hr.le) hκ)
  refine high_price_unit_of_jets (B := D * (L / r * κ)) (K := 2 * (L / r * κ))
    (high_phase_reading_pair hL hr hκ hw hW) (jets hL hr hκ hw hW 1) ?_
  intro u hu y v hy hyW hv hSupport
  exact (high_phase_reading_low hL hr hκ hw hW hy hyW hu.1 hv hSupport).mono
    (high_price_low_mono hM hu y v)

/-- The free quadratic energy has a common strong and low-frequency price on the unit ball. -/
theorem high_price_free : HighPhasePrice {z : E | ‖z‖ ≤ 1} strongFree := by
  obtain ⟨D, _, jets⟩ := newton_kernel_free
  have hPair : NewtonKernelPair strongFree :=
    NewtonKernelPair.of_exists fun z => ⟨z, strongFree_hasFDerivAt z⟩
  refine high_price_unit_of_jets (B := D) (K := 2) hPair
    (jets 1 zero_lt_one le_rfl) ?_
  intro u hu y v hy hyW hv hSupport
  have hd := strongFree_hasFDerivAt (newtonPoint y)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  exact (newton_inverse_low hy hyW hu.1 hv hSupport).trans
    (high_price_low_mono (by norm_num) hu y v)

end QG.Scalar.Fields
