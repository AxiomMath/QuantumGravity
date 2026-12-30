import QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg
import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
import QG.Scalar.Geometry.Normalization.Vacuum

/-! The ordered reserve filter bounds the scale of an active subtraction reading. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Canonical.CellRegion (Profiles omega)
open Canonical.RadialDelay (legEnergy)
open QG.Scalar.Geometry (lower_X weighted_amplitude_of_X)
open private energy_annuli_density_norm window_weight_pair
  from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private energy_density from QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
open private trialOrderedSubtractionFilter from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements

set_option autoImplicit false
set_option maxRecDepth 8192

/-- A nonzero reserve multiplier requires `4 * h * ω > 3`. The resulting
frequency bound pays for the reserve reading with one weighted energy norm. -/
theorem high_reserve_reading {c : Constants} (F : Profiles) {j : ℕ} (q : ℝ)
    {h : ℝ} (hh : 1 ≤ h) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {f : Amp}
    (hy : X 1 (toEnergy c f)) :
    newtonReading f L r (newtonOrderedLeg c F j q r h 4) ≤
      (4 * c.length ^ 2 / c.mass) * h ^ 2 * (r / L) * xNorm 1 (toEnergy c f) ^ 2 := by
  let y := toEnergy c f
  let s := L / r
  let ω (k : Space3) := s⁻¹ * (c.length * ‖k‖)
  let w (k : Space3) := trialOrderedSubtractionFilter h (ω k)
  let D := 2 * h * s⁻¹ * c.length
  have hs : 0 < s := div_pos hL hr
  have hm := planck_pos c
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hD : 0 ≤ D := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hh₀.le) (inv_nonneg.mpr hs.le))
    (Real.sqrt_nonneg _)
  have hw : Measurable w := by
    unfold w trialOrderedSubtractionFilter ω
    fun_prop
  have hRange (k : Space3) : w k ∈ Icc (0 : ℝ) 1 := by
    change trialOrderedSubtractionFilter h (ω k) ∈ _
    unfold trialOrderedSubtractionFilter
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  have hDom (k : Space3) : |w k| ≤ D * bracket k ^ 1 := by
    by_cases hZero : w k = 0
    · rw [hZero, abs_zero]
      exact mul_nonneg hD (pow_nonneg (Real.sqrt_nonneg _) _)
    have hSupport : 0 < 4 * h * ω k - 3 := by
      by_contra! hFloor
      apply hZero
      unfold w trialOrderedSubtractionFilter
      rw [Real.smoothTransition.zero_of_nonpos hFloor, zero_mul]
    have hBracket : ‖k‖ ≤ bracket k :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ 1 := by rw [abs_of_nonneg (hRange k).1]; exact (hRange k).2
      _ ≤ 2 * h * ω k := by linarith only [hSupport]
      _ = D * ‖k‖ := by dsimp only [D, ω]; ring
      _ ≤ _ := by rw [pow_one]; exact mul_le_mul_of_nonneg_left hBracket hD
  obtain ⟨hAmp, hNorm⟩ := weighted_amplitude_of_X hy hw hDom
  have hSq (k : Space3) : ScalarModel.sq (weightedAmp y w) k = w k ^ 2 * ScalarModel.sq y k := by
    simp only [ScalarModel.sq, weightedAmp, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (hRange k).1, mul_pow, Finset.mul_sum]
  have hRead : newtonReading f L r (newtonOrderedLeg c F j q r h 4) =
      (s / c.mass) * ∫ k, w k ^ 2 * ScalarModel.sq y k := by
    rw [newtonReading, window_weight_pair, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun k => ?_
    have hω : omega c r (L⁻¹ • k) = ω k := by
      rw [omega, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
      dsimp only [ω, s]
      rw [inv_div, div_eq_mul_inv]
      ring
    have hLeg (p : Space3) : newtonOrderedLeg c F j q r h 4 p =
        legEnergy c p * trialOrderedSubtractionFilter h (omega c r p) ^ 2 := rfl
    change newtonPulledWeight L r (newtonOrderedLeg c F j q r h 4) k * ScalarModel.sq f k =
      (s / c.mass) * (w k ^ 2 * ScalarModel.sq y k)
    rw [newtonPulledWeight, hLeg, hω]
    change L ^ 2 * (legEnergy c (L⁻¹ • k) * w k ^ 2 / r) * ScalarModel.sq f k =
      (s / c.mass) * (w k ^ 2 * ScalarModel.sq (toEnergy c f) k)
    rw [energy_density, legEnergy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    dsimp only [s]
    field_simp
  calc
    _ = (s / c.mass) * ∫ k, w k ^ 2 * ScalarModel.sq y k := hRead
    _ = (s / c.mass) * normAmp (weightedAmp y w) ^ 2 := by
      simp_rw [← hSq]
      rw [energy_annuli_density_norm _ hAmp]
    _ ≤ (s / c.mass) * (D * xNorm 1 y) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2) (div_nonneg hs.le hm.le)
    _ = _ := by
      dsimp only [D, s, y]
      rw [inv_div]
      field_simp [hL.ne', hr.ne', hm.ne']
      ring

/-- Reaching the reserve threshold on the weighted unit ball bounds the
laboratory-to-dyad scale ratio by a constant times the squared height. -/
theorem high_reserve_floor {c : Constants} {a : ℝ} (ha : 0 < a)
    (F : Profiles) {j : ℕ} (q : ℝ) {h : ℝ} (hh : 1 ≤ h)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {f : Amp} (hy : X 2 (toEnergy c f))
    (hY : xNorm 1 (toEnergy c f) ≤ 1)
    (hReading : a / 8 ≤ newtonReading f L r (newtonOrderedLeg c F j q r h 4)) :
    L / r ≤ (4 * c.length ^ 2 / c.mass / (a / 8)) * h ^ 2 := by
  let K := 4 * c.length ^ 2 / c.mass
  have hK : 0 ≤ K := by dsimp only [K]; positivity [planck_pos c]
  have hY₀ : 0 ≤ xNorm 1 (toEnergy c f) := Real.sqrt_nonneg _
  have hEnergy : xNorm 1 (toEnergy c f) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hY₀ hY 2
  have hBound := hReading.trans (high_reserve_reading F q hh hL hr (lower_X (by decide) hy).1)
  have hRatio : (L / r) * (r / L) = 1 := by field_simp
  have hMul : (L / r) * (a / 8) ≤ K * h ^ 2 := calc
    _ ≤ (L / r) * (K * h ^ 2 * (r / L) * xNorm 1 (toEnergy c f) ^ 2) :=
      mul_le_mul_of_nonneg_left hBound (div_nonneg hL.le hr.le)
    _ = K * h ^ 2 * ((L / r) * (r / L)) * xNorm 1 (toEnergy c f) ^ 2 := by ring
    _ ≤ _ := by
      rw [hRatio, mul_one]
      exact mul_le_of_le_one_right (mul_nonneg hK (sq_nonneg _)) hEnergy
  calc
    _ ≤ (K * h ^ 2) / (a / 8) := (le_div_iff₀ (by positivity)).mpr hMul
    _ = _ := by dsimp only [K]; ring

end QG.Scalar.Fields
