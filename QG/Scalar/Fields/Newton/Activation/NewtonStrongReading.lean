import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
import QG.Scalar.Fields.Newton.Activation.NewtonActivationLeg
import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! The strong activation reading on the active mass support. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Geometry.Dirichlet
open Canonical.CellRegion (Profiles omega)
open Canonical.RadialDelay (legEnergy)
open private window_weight_pair energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private energy_density from QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy

set_option autoImplicit false

/-- The order-two budget and the active mass support control the strong reading
uniformly over the activation profiles and the positive shell scales. -/
theorem newton_strong_reading {c : Constants} {a L r : ℝ} (ha : 0 < a) (hL : 0 < L) (hr : 0 < r)
    {f : Amp} (hy : X 2 (toEnergy c f))
    (hY : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)))
    (hMass : movingOrderedWaitTaylorMassProfile c a (L / r * normAmp (toEnergy c f) ^ 2) ≠ 0)
    (F : Profiles) (j : ℕ) {ζ : ℝ → ℝ} (hζ : ∀ w, |ζ w| ≤ 1) :
    newtonReading f L r (newtonActivationLeg c F j r ζ 0) ≤ 25 * a := by
  let y := toEnergy c f
  let q := L / r
  let d := r / L
  have hq : 0 < q := div_pos hL hr
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hma := mul_pos hm ha
  have hyA := amplitude_norm_of_X hy
  have hsqrt := Real.sqrt_nonneg (c.mass * a)
  have hSmall : xNorm 2 y ≤ Real.sqrt (c.mass * a) / 4 :=
    hY.trans (div_le_div_of_nonneg_left hsqrt (by norm_num) (by nlinarith [sq_nonneg c.length]))
  have hNormSq : normAmp y ^ 2 ≤ (c.mass * a) / 16 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hyA.2.trans hSmall) 2
    rwa [div_pow, Real.sq_sqrt hma.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at h
  have hSupport := movingOrderedWaitTaylorMassProfile_support c ha hMass
  have hq₁ : 1 ≤ q := by
    by_contra! hlt
    have hlow : (5 / 8 : ℝ) * (c.mass * a) < q * normAmp y ^ 2 := hSupport.1
    have hle := mul_le_of_le_one_left (sq_nonneg (normAmp y)) hlt.le
    linarith
  have hd₁ : d ≤ 1 := (div_le_one hL).mpr ((one_le_div hr).mp hq₁)
  have hd₀ : 0 ≤ d := (div_pos hr hL).le
  have hx₀ : 0 ≤ xNorm 2 y := Real.sqrt_nonneg _
  have hWeighted : c.length ^ 4 * (xNorm 2 y) ^ 2 ≤ (c.mass * a) / 16 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (1 + c.length ^ 2))).mp hY
    have hScaled : c.length ^ 2 * xNorm 2 y ≤ Real.sqrt (c.mass * a) / 4 := by
      nlinarith
    have hSq := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hx₀) hScaled 2
    rwa [mul_pow, ← pow_mul, div_pow, Real.sq_sqrt hma.le,
      show (2 * 2 : ℕ) = 4 by decide, show (4 : ℝ) ^ 2 = 16 by norm_num] at hSq
  let w := newtonActivationLeg c F j r ζ 0
  let g (k : Space3) := (2 * q / c.mass) * ScalarModel.sq y k +
    (2 * c.length ^ 4 / c.mass) * ScalarModel.sq (xWeight 2 y) k
  have hI : Integrable (ScalarModel.sq y) volume := integrable_finsetSum _ fun i _ => sqInt (hyA.1.1 i)
  have hX : Integrable (ScalarModel.sq (xWeight 2 y)) volume :=
    integrable_finsetSum _ fun i _ => sqInt (hy.1 i)
  have hPoint (k : Space3) : ‖newtonPulledWeight L r w k * ScalarModel.sq f k‖ ≤ g k := by
    let ω := omega c r (L⁻¹ • k)
    have hω : ω = d * (c.length * ‖k‖) := by
      dsimp only [ω, d, omega]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le]
      ring
    have hω₄ : q * ω ^ 4 ≤ c.length ^ 4 * (1 + ‖k‖ ^ 2) ^ 2 := by
      calc
        _ = d ^ 3 * (c.length ^ 4 * ‖k‖ ^ 4) := by rw [hω]; dsimp only [q, d]; field_simp
        _ ≤ c.length ^ 4 * ‖k‖ ^ 4 := mul_le_of_le_one_left (by positivity) (pow_le_one₀ hd₀ hd₁)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖k‖]) (by positivity)
    have hEq : newtonPulledWeight L r w k * ScalarModel.sq f k =
        (q / c.mass) * ((1 + ω ^ 2) ^ 2 * ζ ω ^ 2) * ScalarModel.sq y k := by
      change L ^ 2 * (legEnergy c (L⁻¹ • k) * ((1 + ω ^ 2) ^ 2 * ζ ω ^ 2) / r) * ScalarModel.sq f k = _
      rw [show ScalarModel.sq y k = c.hbar * ‖k‖ * ScalarModel.sq f k from energy_density c f k,
        legEnergy, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le]
      dsimp only [q]
      field_simp
    have hSqY : 0 ≤ ScalarModel.sq y k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSqX : ScalarModel.sq (xWeight 2 y) k = (1 + ‖k‖ ^ 2) ^ 2 * ScalarModel.sq y k := by
      simp only [xWeight, bracket, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k‖ ^ 2),
        weightedAmp, ScalarModel.sq, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖k‖ ^ 2), mul_pow, Finset.mul_sum]
    have hz : ζ ω ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hζ ω) 2
    rw [hEq, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (q / c.mass) * (1 + ω ^ 2) ^ 2 * ScalarModel.sq y k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (sq_nonneg _) hz) (div_nonneg hq.le hm.le)) hSqY
      _ ≤ (q / c.mass) * (2 + 2 * ω ^ 4) * ScalarModel.sq y k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (1 - ω ^ 2)]) (div_nonneg hq.le hm.le)) hSqY
      _ = ((2 * q / c.mass) + (2 / c.mass) * (q * ω ^ 4)) * ScalarModel.sq y k := by ring
      _ ≤ ((2 * q / c.mass) + (2 / c.mass) * (c.length ^ 4 * (1 + ‖k‖ ^ 2) ^ 2)) * ScalarModel.sq y k :=
        mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hω₄ (by positivity))) hSqY
      _ = g k := by
        dsimp only [g]
        rw [hSqX]
        ring
  have hIntegral : newtonReading f L r w ≤ ∫ k, g k := by
    rw [newtonReading, window_weight_pair]
    calc
      _ ≤ ‖∫ k, newtonPulledWeight L r w k * ScalarModel.sq f k‖ := by
        rw [Real.norm_eq_abs]
        exact le_abs_self _
      _ ≤ _ := norm_integral_le_of_norm_le ((hI.const_mul _).add (hX.const_mul _)) (ae_of_all _ hPoint)
  refine hIntegral.trans ?_
  dsimp only [g]
  rw [integral_add (hI.const_mul _) (hX.const_mul _), integral_const_mul, integral_const_mul,
    energy_annuli_density_norm _ hyA.1, energy_annuli_density_norm _ hy]
  have hUnweighted : (2 * q / c.mass) * normAmp y ^ 2 ≤ (7 / 2) * a := by
    calc
      _ = (2 / c.mass) * (q * normAmp y ^ 2) := by ring
      _ ≤ (2 / c.mass) * ((7 / 4) * (c.mass * a)) :=
        mul_le_mul_of_nonneg_left hSupport.2.le (by positivity)
      _ = _ := by
        field_simp
        norm_num
  have hQuadratic : (2 * c.length ^ 4 / c.mass) * normAmp (xWeight 2 y) ^ 2 ≤ a / 8 := by
    calc
      _ = (2 / c.mass) * (c.length ^ 4 * (xNorm 2 y) ^ 2) := by rw [xNorm]; ring
      _ ≤ (2 / c.mass) * ((c.mass * a) / 16) := mul_le_mul_of_nonneg_left hWeighted (by positivity)
      _ = _ := by
        field_simp
        norm_num
  linarith

end QG.Scalar.Fields
