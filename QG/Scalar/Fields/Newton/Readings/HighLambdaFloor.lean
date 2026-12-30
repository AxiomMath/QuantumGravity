import QG.Scalar.Fields.Newton.Activation.NewtonActivationValue
import QG.Scalar.Fields.Newton.Activation.NewtonSoftReadings
import QG.Scalar.Geometry.Normalization.Vacuum

/-! The frequency support of the first lambda reading limits the scale of an active dyad. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Canonical.CellRegion (Profiles scale)
open Canonical.RadialDelay (Design UpperMesh)
open QG.Scalar.Geometry (lower_X weighted_amplitude_of_X)
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private trialLength_pos from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private softLambda from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

/-- On the lambda support the square of the frequency pays for the squared
filter, so one weighted energy norm controls the reading by a factor of `r/L`. -/
theorem high_lambda_reading {c : Constants} (F : Profiles) {j : ℕ} (hj : 3 ≤ j)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (ζ : ℝ → ℝ) {f : Amp}
    (hy : X 1 (toEnergy c f)) :
    newtonReading f L r (newtonActivationLeg c F j r ζ 1) ≤
      (4 * c.length^2 / c.mass) * (j : ℝ)^2 * (r/L) * xNorm 1 (toEnergy c f)^2 := by
  let y := toEnergy c f
  let q := L / r
  let ω (k : Space3) := q⁻¹ * (c.length * ‖k‖)
  let w (k : Space3) := F.lambda j (ω k)
  let D := 2 * (j : ℝ) * q⁻¹ * c.length
  have hq : 0 < q := div_pos hL hr
  have hm := planck_pos c
  have hjReal : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj₂ : 0 < 2 * (j : ℝ) := mul_pos (by norm_num) hjReal
  have hD : 0 ≤ D := mul_nonneg
    (mul_nonneg hj₂.le (inv_pos.mpr hq).le) (trialLength_pos (c := c)).le
  have hw : Measurable w := ((F.lambdaSmooth j 0).continuous.measurable.comp (by unfold ω; fun_prop))
  have hDom (k : Space3) : |w k| ≤ D * bracket k ^ 1 := by
    by_cases hz : w k = 0
    · rw [hz, abs_zero]
      exact mul_nonneg hD (pow_nonneg (Real.sqrt_nonneg _) _)
    · have hSupport : ω k ∈ tsupport (F.lambda j) :=
        subset_closure (show ω k ∈ Function.support (F.lambda j) from hz)
      have hFloor := mul_lt_mul_of_pos_left (F.lambdaSupport j hj hSupport).1 hj₂
      rw [mul_inv_cancel₀ hj₂.ne'] at hFloor
      have hRange := F.lambdaRange j (ω k)
      have hBracket : ‖k‖ ≤ bracket k :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
      calc
        _ ≤ 1 := by simpa only [w, abs_of_nonneg hRange.1] using hRange.2
        _ ≤ 2 * (j : ℝ) * ω k := hFloor.le
        _ = D * ‖k‖ := by dsimp only [D, ω]; ring
        _ ≤ _ := by rw [pow_one]; exact mul_le_mul_of_nonneg_left hBracket hD
  obtain ⟨hAmp, hNorm⟩ := weighted_amplitude_of_X hy hw hDom
  have hSq (k : Space3) : ScalarModel.sq (weightedAmp y w) k = w k ^ 2 * ScalarModel.sq y k := by
    have hNonneg : 0 ≤ w k := (F.lambdaRange j (ω k)).1
    simp only [ScalarModel.sq, weightedAmp, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg hNonneg, mul_pow, Finset.mul_sum]
  calc
    _ = (q / c.mass) * ∫ k, w k ^ 2 * ScalarModel.sq y k :=
      newton_soft_readings c F j hL hr ζ f (0 : Fin 6)
    _ = (q / c.mass) * normAmp (weightedAmp y w)^2 := by
      simp_rw [← hSq]
      rw [energy_annuli_density_norm _ hAmp]
    _ ≤ (q / c.mass) * (D * xNorm 1 y)^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2) (div_nonneg hq.le hm.le)
    _ = _ := by
      dsimp only [D, q, y]
      rw [inv_div]
      field_simp [hL.ne', hr.ne', hm.ne']
      ring

/-- A reading at the activation threshold forces a uniform upper bound
on the laboratory-to-dyad scale ratio. -/
theorem high_lambda_floor {c : Constants} {a : ℝ} (ha : 0 < a)
    (F : Profiles) {j : ℕ} (hj : 3 ≤ j) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (ζ : ℝ → ℝ) {f : Amp} (hy : X 2 (toEnergy c f))
    (hY : xNorm 1 (toEnergy c f) ≤ 1)
    (hReading : a/8 ≤ newtonReading f L r (newtonActivationLeg c F j r ζ 1)) :
    L/r ≤ (4 * c.length^2 / c.mass / (a/8)) * (j : ℝ)^2 := by
  let K := 4 * c.length^2 / c.mass
  have hK : 0 ≤ K := by dsimp only [K]; positivity [planck_pos c]
  have hY₀ : 0 ≤ xNorm 1 (toEnergy c f) := Real.sqrt_nonneg _
  have hEnergy : xNorm 1 (toEnergy c f)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hY₀ hY 2
  have hBound := hReading.trans (high_lambda_reading F hj hL hr ζ (lower_X (by decide) hy).1)
  have hRatio : (L/r) * (r/L) = 1 := by field_simp
  have hMul : (L/r) * (a/8) ≤ K * (j : ℝ)^2 := calc
    _ ≤ (L/r) * (K * (j : ℝ)^2 * (r/L) * xNorm 1 (toEnergy c f)^2) :=
      mul_le_mul_of_nonneg_left hBound (div_nonneg hL.le hr.le)
    _ = K * (j : ℝ)^2 * ((L/r) * (r/L)) * xNorm 1 (toEnergy c f)^2 := by ring
    _ ≤ _ := by
      rw [hRatio, mul_one]
      exact mul_le_of_le_one_right (mul_nonneg hK (sq_nonneg _)) hEnergy
  calc
    _ ≤ (K * (j : ℝ)^2) / (a/8) := (le_div_iff₀ (by positivity)).mpr hMul
    _ = _ := by dsimp only [K]; ring

/-- A nonzero value of the actual activation supplies the lambda threshold
through its soft gate. -/
theorem high_activation_lambda_floor {c : Constants} {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (i : ℕ)
    (hj : 3 ≤ d.windows.stage (scale i)) (ζ : ℝ → ℝ) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hy : X 2 (toEnergy c f)) (hY : xNorm 1 (toEnergy c f) ≤ 1)
    (hActive : newtonActivationValue d F a i ζ f L ≠ 0) :
    L / scale i ≤ (4 * c.length^2 / c.mass / (a/8)) * (d.windows.stage (scale i) : ℝ)^2 := by
  have hr : 0 < scale i := by unfold scale; positivity
  refine high_lambda_floor ha F hj hL hr ζ hy hY ?_
  by_contra! hBelow
  have hGate : softLambda a (newtonReading f L (scale i)
      (newtonActivationLeg c F (d.windows.stage (scale i)) (scale i) ζ 1)) = 0 := by
    unfold softLambda
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, div_le_iff₀ ha, one_mul]
    linarith only [hBelow]
  exact hActive (by simp only [newtonActivationValue, newtonActivationSymbol, hGate, mul_zero, zero_mul])

end QG.Scalar.Fields
