import QG.Scalar.Geometry.CalibrationNative.PhysicalClockDeepSlope
import QG.Scalar.Geometry.CalibrationNative.NativeFittedLowEstimate
import QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

/-! Exact rescaling of the retained fitted infrared residual. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Fields
open NativePlaneLocality
open private amplitude_of_ae from QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality
open private native_affine from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart

/-- The native ordinary tangent multiplies its norm by the radius ratio
and divides its frequency support by the same ratio. -/
theorem native_low_direction_support_norm {R : ℝ} (hR : 0 < R) (j : ℕ)
    {v : Amp} (hv : Amplitude v) {ρ : ℝ}
    (hLow : ∀ k : Space3, ρ ≤ ‖k‖ → v k = 0) :
    let L := R / r j
    let w := native R j (toEnergy units v)
    (∀ k : Space3, ρ / L < ‖k‖ → w k = 0) ∧ normAmp w = L * normAmp v := by
  intro L w
  have hL : 0 < L := div_pos hR (by unfold r; positivity)
  constructor
  · intro k hk
    have hOff : ρ ≤ ‖L • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hL.le, mul_comm]
      exact ((div_lt_iff₀ hL).mp hk).le
    funext i
    change (L : ℂ) * (↑(L ^ (3/2 : ℝ)) * toAmp units (toEnergy units v) (L • k) i) = 0
    simp [toAmp, toEnergy, weightedAmp, hLow _ hOff]
  · have ha : Amplitude (toAmp units (toEnergy units v)) :=
      amplitude_of_ae hv (toAmp_toEnergy units v).symm
    change normAmp (L • dilate L (toAmp units (toEnergy units v))) = _
    rw [normAmp_smul_real (dilate_valid hL ha) hL.le, normAmp_dilate hL,
      normAmp_congr (toAmp_toEnergy units v)]

/-- A native retained residual with its physical translation price
renormalizes to the original free slope plus the same price times
(2/sqrt{R/r_j}). The direction is in the taper plateau. -/
theorem native_low_residual_to_physical {s : Schedule} {j : ℕ} (S : Stage s j)
    (b : Fits) {R : ℝ} (hR : 0 < R) {y v : Amp}
    (hy : Amplitude (toAmp units y)) (hv : Amplitude v) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hLow : ∀ k : Space3, ρ ≤ ‖k‖ → v k = 0)
    (hTap : ρ / (R / r j) ≤ s.band j / 2) {C d : ℝ} :
    let u := toEnergy units v
    let w (τ : ℝ) := native R j y + τ • native R j u
    HasDerivAt (fun τ : ℝ => b.energy j (w τ)) d 0 →
    |d - deriv (regularEnergyNativeFree S ∘ w) 0| ≤
      C * (Real.sqrt (units.hbar * (4 * (ρ / (R / r j)))) * normAmp (native R j u)) →
    ∃ g : ℝ, HasDerivAt (fun τ : ℝ => (r j / R) * b.energy j (native R j (y + τ • u))) g 0 ∧
      |g - 2 * (pairAmp y u).re| ≤
        (2 * C / Real.sqrt (R / r j)) * Real.sqrt (units.hbar * ρ) * normAmp v := by
  intro u w hd hBound
  let L := R / r j
  have hj : 0 < r j := by unfold r; positivity
  have hL : 0 < L := div_pos hR hj
  have hScale : r j / R = L⁻¹ := by dsimp [L]; rw [inv_div]
  obtain ⟨hSupport, hNorm⟩ := native_low_direction_support_norm hR j hv hLow
  have hu : Amplitude (toAmp units u) :=
    amplitude_of_ae hv (toAmp_toEnergy units v).symm
  have hFree := native_tapered_free_slope_eq S hR hy hu
    (fun k hk => hSupport k (hTap.trans_lt hk))
  let f : ℝ := deriv (regularEnergyNativeFree S ∘ w) 0
  have hFreeEq : (r j / R) * f = 2 * (pairAmp y u).re := by
    have h := hFree.deriv
    simpa only [native_affine, w, f, Function.comp_def, deriv_const_mul_field] using h
  refine ⟨(r j / R) * d, ?_, ?_⟩
  · simpa only [native_affine, w] using hd.const_mul (r j / R)
  rw [← hFreeEq, ← mul_sub, abs_mul, abs_of_pos (div_pos hj hR)]
  refine (mul_le_mul_of_nonneg_left hBound (div_pos hj hR).le).trans_eq ?_
  rw [hNorm, hScale]
  have hSqrt :
      Real.sqrt (units.hbar * (4 * (ρ/L))) =
        2 * Real.sqrt (units.hbar * ρ) / Real.sqrt L := by
    rw [show units.hbar * (4 * (ρ/L)) = (4 * (units.hbar * ρ)) / L by ring,
      Real.sqrt_div (mul_nonneg (by norm_num) (mul_nonneg units.quantum.le hρ)), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
      show Real.sqrt (4 : ℝ) = 2 by norm_num]
  rw [hSqrt]
  change L⁻¹ * (C * ((2 * Real.sqrt (units.hbar * ρ) / Real.sqrt L) *
    (L * normAmp v))) = (2 * C / Real.sqrt L) * Real.sqrt (units.hbar * ρ) * normAmp v
  field_simp

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
