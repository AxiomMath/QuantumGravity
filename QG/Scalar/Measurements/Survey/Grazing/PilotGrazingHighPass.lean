import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthSpace
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! A high-frequency cutoff for the inverse energy multiplier. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Set QG.ScalarModel QG.Boson
open private weighted_amp_of_bound normAmp_weighted_le from
  QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

/-- The inverse energy estimate for a rotation-invariant cutoff at positive radius. -/
theorem pilotGrazingHighPass_scaled (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ T : Amp → Amp, StationRotationMap T ∧
    ∀ v m : Amp, Amplitude v → Amplitude (toEnergy c m) →
      (∀ k, ‖k‖ < a → m k = 0) →
      normAmp (T (toAmp c v) - m) ≤ (Real.sqrt (c.hbar * a))⁻¹ * normAmp (v - toEnergy c m) := by
  let S : Set Space3 := {k | a ≤ ‖k‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  let ρ := S.indicator (fun _ => (1 : ℝ))
  let T (f : Amp) := weightedAmp f ρ
  have hρ : Measurable ρ := measurable_const.indicator hS
  have hρAbs (k : Space3) : |ρ k| ≤ 1 := by
    by_cases hk : k ∈ S <;> simp [ρ, hk]
  refine ⟨T, ⟨⟨1, ?_⟩, ?_⟩, ?_⟩
  · intro f hf
    refine ⟨weighted_amp_of_bound hf hρ zero_le_one hρAbs,
      normAmp_weighted_le hf hρ zero_le_one hρAbs, fun g _ a => Filter.EventuallyEq.of_eq ?_⟩
    funext k
    simp only [T, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (ρ k) a]
  · intro U f _
    apply Filter.EventuallyEq.of_eq
    funext k
    have hRadial : ρ (U.symm k) = ρ k := by
      simp only [ρ, indicator, S, mem_ofPred_eq, U.symm.norm_map]
    simp only [T, weightedAmp, QG.Scalar.Laboratory.facePastRotateAmp, Matrix.mulVec_smul, hRadial]
  · intro v m hv hm hOff
    let w := S.indicator (fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹)
    have hw : Measurable w :=
      (by fun_prop : Measurable (fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖))⁻¹)).indicator hS
    have hC : 0 ≤ (Real.sqrt (c.hbar * a))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hwAbs (k : Space3) : |w k| ≤ (Real.sqrt (c.hbar * a))⁻¹ := by
      by_cases hk : k ∈ S
      · rw [show w k = (Real.sqrt (c.hbar * ‖k‖))⁻¹ from indicator_of_mem hk _,
          abs_of_nonneg (by positivity)]
        exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos c.quantum ha))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk c.quantum.le))
      · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
        exact hC
    have hEq : T (toAmp c v) - m = weightedAmp (v - toEnergy c m) w := by
      funext k
      by_cases hk : k ∈ S
      · have hs : 0 < Real.sqrt (c.hbar * ‖k‖) :=
          Real.sqrt_pos.mpr (mul_pos c.quantum (ha.trans_le hk))
        simp only [T, ρ, w, weightedAmp, indicator_of_mem hk, Pi.sub_apply, toAmp, toEnergy,
          one_smul, one_mul, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne']
      · simp only [T, ρ, w, weightedAmp, indicator_of_notMem hk, Pi.sub_apply, zero_smul,
          hOff k (lt_of_not_ge hk), sub_zero]
    rw [hEq]
    exact normAmp_weighted_le (amplitude_sub hv hm) hw hC hwAbs

/-- The inverse energy estimate at unit cutoff radius. -/
theorem pilotGrazingHighPass (c : Constants) :
    ∃ T : Amp → Amp, StationRotationMap T ∧
    ∀ v m : Amp, Amplitude v → Amplitude (toEnergy c m) →
      (∀ k, ‖k‖ < 1 → m k = 0) →
      normAmp (T (toAmp c v) - m) ≤ (Real.sqrt c.hbar)⁻¹ * normAmp (v - toEnergy c m) := by
  simpa only [mul_one] using pilotGrazingHighPass_scaled c (a := 1) zero_lt_one

theorem pilotGrazingPassAt (c : Constants) (a : ℕ) :
    ∃ L ≥ (1:ℝ), ∀ {t : ℝ}, 1 ≤ t → ∀ {K : ℝ}, t^36 ≤ Real.sqrt K →
    ∃ T : Amp → Amp, StationRotationMap T ∧
    ∀ v m : Amp, Amplitude v → Amplitude (toEnergy c m) →
      (∀ k, ‖k‖ < K/16 → m k = 0) →
      normAmp (v - toEnergy c m) ≤ 3*(t⁻¹)^a →
      normAmp (T (toAmp c v) - m) ≤ L*(t⁻¹)^(a+36) := by
  let C := (Real.sqrt c.hbar)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨max 1 (12*C), le_max_left _ _, ?_⟩
  intro t ht K hK
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hK₀ : 0 < K := Real.sqrt_pos.mp ((pow_pos ht₀ 36).trans_le hK)
  obtain ⟨T, hT, hPass⟩ := pilotGrazingHighPass_scaled c (a := K/16) (by positivity)
  refine ⟨T, hT, ?_⟩
  intro v m hv hm hOff hNear
  have hScale : (Real.sqrt (c.hbar * (K/16)))⁻¹ = 4 * C * (Real.sqrt K)⁻¹ := by
    dsimp only [C]
    rw [Real.sqrt_mul c.quantum.le, Real.sqrt_div hK₀.le,
      show Real.sqrt (16 : ℝ) = 4 by norm_num, mul_inv, inv_div, div_eq_mul_inv]
    ring
  have hInv : (Real.sqrt K)⁻¹ ≤ (t⁻¹)^36 := by
    rw [inv_pow]
    exact inv_anti₀ (pow_pos ht₀ _) hK
  calc
    _ ≤ (Real.sqrt (c.hbar * (K/16)))⁻¹ * normAmp (v - toEnergy c m) := hPass v m hv hm hOff
    _ ≤ (Real.sqrt (c.hbar * (K/16)))⁻¹ * (3*(t⁻¹)^a) :=
      mul_le_mul_of_nonneg_left hNear (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (12*C) * (Real.sqrt K)⁻¹ * (t⁻¹)^a := by
      rw [hScale]
      ring
    _ ≤ (12*C) * (t⁻¹)^36 * (t⁻¹)^a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity)
    _ = (12*C) * (t⁻¹)^(a+36) := by rw [mul_assoc, ← pow_add, Nat.add_comm 36 a]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem pilotGrazingSharpPass (c : Constants) :
    ∃ L ≥ (1:ℝ), ∀ {t : ℝ}, 1 ≤ t → ∀ {K : ℝ}, t^36 ≤ Real.sqrt K →
    ∃ T : Amp → Amp, StationRotationMap T ∧
    ∀ {N : ℕ}, (N:ℝ) = t^32 → ∀ v m : Amp, Amplitude v → Amplitude (toEnergy c m) →
      (∀ k, ‖k‖ < K/16 → m k = 0) →
      normAmp (v - toEnergy c m) ≤ 3*((N:ℝ)⁻¹)^10 →
      normAmp (T (toAmp c v) - m) ≤ L*(t⁻¹)^356 := by
  obtain ⟨L, hL, hPass⟩ := pilotGrazingPassAt c 320
  refine ⟨L, hL, ?_⟩
  intro t ht K hK
  obtain ⟨T, hT, hAt⟩ := hPass ht hK
  refine ⟨T, hT, ?_⟩
  intro N hN v m hv hm hOff hNear
  apply hAt v m hv hm hOff
  rwa [hN, ← inv_pow, ← pow_mul] at hNear

end QG.Scalar.Measurements.Stations
