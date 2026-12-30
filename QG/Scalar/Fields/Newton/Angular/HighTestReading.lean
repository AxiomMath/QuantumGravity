import QG.Scalar.Fields.Newton.Angular.HighAngularEstimate
import QG.Scalar.Fields.Newton.Angular.HighDirectionalMask
import QG.Scalar.Fields.Newton.Angular.HighLowLine
import QG.Scalar.Fields.Newton.Angular.HighPriceReading

/-! Reading bounds along the actual low test. Every non-strong
guard coordinate uses the smaller leg weight. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private weakNorm weakNorm_nonneg weakPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private mask_leg_bound from QG.Scalar.Fields.Newton.Angular.HighDirectionalMask

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private abbrev E := ↥freeSpace

/-- A common unit for testing an additive reading. -/
theorem high_test_reading {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) (p v : E)
    (hTest : |fderiv ℝ (newtonStrongReading hL hr hκ hw hW) p v| ≤
      2 * (L/r*κ) * weakNorm p ^ 2) :
    HighDirectionalJets 1 (0:ℝ) (highLowDirection v) 0
      (fun z => newtonStrongReading hL hr hκ hw hW (p+z)) (2 * (L/r*κ) * weakNorm p ^ 2) := by
  let M := newtonEnergyMultiplier hL hr hκ hw hW
  have hM : weakNorm (M p) ≤ L/r*κ * weakNorm p :=
    newtonEnergyMultiplier_weak_bound hL hr hκ hw hW p
  refine high_low_line.mpr ⟨(high_price_reading hL hr hκ hw hW).smooth,?_,hTest⟩
  change |(2:ℝ)⁻¹ * trialWeakPhasePair (M p) p| ≤ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  calc
    _ ≤ 2 * (weakNorm (M p) * weakNorm p) :=
      (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans (weakPair_abs _ _)
    _ ≤ 2 * ((L/r*κ * weakNorm p) * weakNorm p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (weakNorm_nonneg p)) (by norm_num)
    _ = _ := by ring

private theorem low_test_scale {y v : Amp} {t u α K d : ℝ}
    (hI : normAmp (weightAmp newtonInverseFrequency y) ≤ t)
    (hu : u ∈ Ioc (0:ℝ) 1) (hα : 0 ≤ α)
    (hScale : α*t*Real.sqrt u*normAmp v ≤ d^2) (hK : 0 ≤ K)
    {x : E} {f : E → ℝ}
    (h : |fderiv ℝ f x (newtonPoint v)| ≤
      K * normAmp (weightAmp newtonInverseFrequency y) * u * normAmp v) :
    |fderiv ℝ f x (α • newtonPoint v)| ≤ K*d^2 := by
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans hI
  have hv : 0 ≤ normAmp v := Real.sqrt_nonneg _
  have hu' := Real.le_sqrt_of_sq_le (by nlinarith [hu.1,hu.2] : u^2 ≤ u)
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hα]
  calc
    _ ≤ α * (K * t * Real.sqrt u * normAmp v) := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hI hK)
        hu' hu.1.le (mul_nonneg hK ht)) hv)) hα
    _ = K*(α*t*Real.sqrt u*normAmp v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale hK

section Low

variable {c : Constants} {y v : Amp} {u t α : ℝ} (hy : X 2 y)
    (hw : Amplitude (weightAmp newtonInverseFrequency y))
    (hI : normAmp (weightAmp newtonInverseFrequency y) ≤ t)
    (hu : u ∈ Ioc (0:ℝ) 1) (hv : X 2 v) (hs : ∀ k, u ≤ ‖k‖ → v k = 0)
    (hα : 0 ≤ α) (hScale : α*t*Real.sqrt u*normAmp v ≤ weakNorm (newtonPoint y)^2)

include hy hw hI hu hv hs hα hScale

/-- Normalize the line by the incoming low-frequency weight before
testing the ordered measurements or the six soft guard legs. -/
theorem high_low_reading {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hMeas : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    HighDirectionalJets 1 (0:ℝ) (highLowDirection (α • newtonPoint v)) 0
      (fun z => newtonStrongReading hL hr hκ hMeas hW (newtonPoint y+z))
      (2 * (L/r*κ) * weakNorm (newtonPoint y) ^ 2) :=
  high_test_reading hL hr hκ hMeas hW _ _
    (low_test_scale hI hu hα hScale (by positivity)
      (high_phase_reading_low hL hr hκ hMeas hW hy hw hu.1 hv hs).2)

/-- The only multiplier extending to zero momentum is the unrestricted
free energy. It has the same normalized price. -/
theorem high_low_free :
    HighDirectionalJets 1 (0:ℝ) (highLowDirection (α • newtonPoint v)) 0
      (fun z => strongFree (newtonPoint y+z)) (2 * weakNorm (newtonPoint y)^2) := by
  refine high_low_line.mpr ⟨high_price_free.smooth,?_,?_⟩
  · rw [strongFree_weakNorm, abs_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  · apply low_test_scale hI hu hα hScale (by norm_num)
    rw [(strongFree_hasFDerivAt _).fderiv]
    exact newton_inverse_low hy hw hu.1 hv hs

end Low

/-- The soft exterior does not incur the price of the angular ramp. -/
theorem high_low_mask (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ C > (0:ℝ), ∀ {y v : Amp} {u t α : ℝ}, X 2 y →
      Amplitude (weightAmp newtonInverseFrequency y) →
      normAmp (weightAmp newtonInverseFrequency y) ≤ t → u ∈ Ioc (0:ℝ) 1 → X 2 v →
      (∀ k, u ≤ ‖k‖ → v k = 0) → 0 ≤ α →
      α*t*Real.sqrt u*normAmp v ≤ weakNorm (newtonPoint y)^2 →
      ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ)
      {L : ℝ} (hL : 0 < L), L / scale i * weakNorm (newtonPoint y)^2 ≤ 2*(c.mass*a) →
      HighDirectionalJets 1 (0:ℝ) (highLowDirection (α • newtonPoint v)) 0
        (fun z => highSoftMask a (fun k => highPhaseActivation d F i hL k.succ (newtonPoint y+z))) C := by
  obtain ⟨C,hC,h⟩ := high_directional_compact 1 (4*a) (by positivity) (high_soft_mask_smooth ha)
  refine ⟨C,hC,?_⟩
  intro y v u t α hy hw hI hu hv hs hα hScale M d F i L hL hBound
  apply h
  intro k
  have hm := planck_pos c
  have hr : 0 < scale i := by unfold scale; positivity
  refine (high_low_reading hy hw hI hu hv hs hα hScale hL hr (by positivity)
    ((high_exterior_read_legs d F i).1 k.succ.succ) (mask_leg_bound d F i k)).mono ?_
  rw [show 2 * (L/scale i * (1/c.mass)) * weakNorm (newtonPoint y)^2 =
    2 * (L/scale i * weakNorm (newtonPoint y)^2) / c.mass by ring]
  exact (div_le_iff₀ hm).mpr (by linarith only [hBound])

end QG.Scalar.Fields
