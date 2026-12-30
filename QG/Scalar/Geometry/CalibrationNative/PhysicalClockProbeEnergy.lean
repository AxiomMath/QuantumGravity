import QG.Scalar.Geometry.CalibrationNative.PhysicalClockProbeMoment
import QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Space-integrated native probe moments priced in energy coordinates. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.NativeProbeRegularity

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Fields
open private scalar_probe_pair_integral from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private toEnergy_native_ae from QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart
open private amplitude_of_ae amplitude_real_smul from QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality

set_option synthInstance.maxSize 2048

private theorem probePower_toAmp_eq_weighted {m : ℕ} (p : Fin m → Amp) {b : ℝ}
    (hOff : ∀ i k, ‖k‖ ≤ b → p i k = 0) (z : Amp) (x : Space3) :
    let w := ({k : Space3 | b ≤ ‖k‖} : Set Space3).indicator
      (fun k => (Real.sqrt (units.hbar * ‖k‖))⁻¹)
    probePower p (DS.translate x (toAmp units z)) =
      probePower p (DS.translate x (weightedAmp z w)) := by
  intro w
  unfold probePower
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  simp only [scalar_probe_pair_integral]
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  by_cases hk : b ≤ ‖k‖
  · have h : k ∈ ({k : Space3 | b ≤ ‖k‖} : Set Space3) := hk
    simp [w, toAmp, weightedAmp, indicator_of_mem h]
  · simp [hOff i k (le_of_not_ge hk)]

/-- A common positive lower probe frequency controls the full Lebesgue
translation moment by energy alone. The input may have arbitrarily large
ordinary amplitude below the probe band. -/
theorem probePower_fourth_integral_toAmp_le {m : ℕ} (p : Fin m → Amp)
    (hp : ∀ i, Annular (p i)) {b : ℝ} (hb : 0 < b)
    (hOff : ∀ i k, ‖k‖ ≤ b → p i k = 0) :
    ∃ C ≥ (0 : ℝ), ∀ {z : Amp}, Amplitude z →
      (∫ x : Space3, probePower p (DS.translate x (toAmp units z)) ^ 2) ≤ C * normAmp z ^ 4 := by
  let D := (m : ℝ) * ∑ i, (2 * Real.pi)^3 *
    (lpNorm (fun k => p i k sc) ⊤ volume)^2 *
    (lpNorm (fun k => p i k sc) 2 volume)^2
  let U : Set Space3 := {k | b ≤ ‖k‖}
  let w := U.indicator (fun k => (Real.sqrt (units.hbar * ‖k‖))⁻¹)
  let K := (Real.sqrt (units.hbar * b))⁻¹
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hU : MeasurableSet U := measurableSet_le measurable_const measurable_norm
  have hw : Measurable w := by
    apply Measurable.indicator _ hU
    fun_prop
  have hWeight (k : Space3) : |w k| ≤ K := by
    by_cases hk : k ∈ U
    · rw [show w k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ from indicator_of_mem hk _, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.2 (mul_pos units.quantum hb))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk units.quantum.le))
    · rwa [show w k = 0 from indicator_of_notMem hk _, abs_zero]
  refine ⟨D * K^4, mul_nonneg hD (pow_nonneg hK _), ?_⟩
  intro z hz
  simp_rw [probePower_toAmp_eq_weighted p hOff z]
  have hCut : Amplitude (weightedAmp z w) := weighted_amp_of_bound hz hw hK hWeight
  have hCost := normAmp_weighted_le hz hw hK hWeight
  calc
    _ ≤ D * normAmp (weightedAmp z w)^4 := probePower_fourth_integral_le p hp hCut
    _ ≤ D * (K * normAmp z)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold normAmp; positivity) hCost 4) hD
    _ = _ := by ring

private theorem normAmp_toEnergy_native {R : ℝ} (hR : 0 < R) (j : ℕ)
    {y : Amp} (hy : Amplitude y) :
    Amplitude (toEnergy units (native R j y)) ∧
      normAmp (toEnergy units (native R j y)) = Real.sqrt (R / r j) * normAmp y := by
  have hL : 0 < R / r j := div_pos hR (by unfold r; positivity)
  have hae := toEnergy_native_ae hR j y
  have hD := dilate_valid hL hy
  refine ⟨amplitude_of_ae (amplitude_real_smul _ hD) hae.symm, ?_⟩
  rw [normAmp_congr hae, normAmp_smul_real hD (Real.sqrt_nonneg _), normAmp_dilate hL]

/-- The original native probe moment on a common list costs exactly the
square of the radius ratio times the fourth power of the physical energy
norm. This bound is uniform in all stages using that list. -/
theorem native_probePower_fourth_integral_energy_le {m : ℕ} (p : Fin m → Amp)
    (hp : ∀ i, Annular (p i)) {b : ℝ} (hb : 0 < b)
    (hOff : ∀ i k, ‖k‖ ≤ b → p i k = 0) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 0 < R → ∀ (j : ℕ) {y : Amp}, Amplitude y →
      (∫ x : Space3, probePower p (DS.translate x (native R j y)) ^ 2) ≤
        C * (R / r j)^2 * normAmp y^4 := by
  obtain ⟨C, hC, hBound⟩ := probePower_fourth_integral_toAmp_le p hp hb hOff
  refine ⟨C, hC, ?_⟩
  intro R hR j y hy
  obtain ⟨hE, hn⟩ := normAmp_toEnergy_native hR j hy
  let z := native R j y
  have hz : Amplitude (toEnergy units z) := hE
  have hPower (x : Space3) :
      probePower p (DS.translate x z) =
        probePower p (DS.translate x (toAmp units (toEnergy units z))) := by
    unfold probePower
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    simp only [scalar_probe_pair_integral]
    apply integral_congr_ae
    filter_upwards [toAmp_toEnergy units z] with k hk
    rw [hk]
  change (∫ x : Space3, probePower p (DS.translate x z) ^ 2) ≤ _
  simp_rw [hPower]
  refine (hBound hz).trans_eq ?_
  rw [hn, mul_pow, show Real.sqrt (R / r j)^4 = ((Real.sqrt (R / r j))^2)^2 by ring,
    Real.sq_sqrt (by unfold r; positivity), mul_assoc]

end QG.Scalar.Geometry.NativeProbeRegularity
