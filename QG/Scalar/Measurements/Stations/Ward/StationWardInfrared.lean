import QG.Scalar.Measurements.Stations.Ward.StationWardSplit
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A smooth infrared split with uniform bounds in the physical amplitude norm. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private annular_weight_away bracket_contDiff from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false

theorem stationWardInfrared (c : Constants) (m : ℕ) :
    ∃ L > (0:ℝ), ∀ f : Amp, Annular f →
      ∃ g h : Amp, Annular g ∧ Annular h ∧ f = g + h ∧
        (∀ p : Space3, 1 ≤ ‖p‖ → g p = 0) ∧
        (∀ p : Space3, ‖p‖ ≤ 1/2 → h p = 0) ∧
        xNorm m (toEnergy c g) ≤ L * normAmp (toEnergy c f) ∧
        normAmp h + normAmp (toEnergy c h) ≤ L * normAmp (toEnergy c f) := by
  let cutoff : ContDiffBump (0 : Space3) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let high (p : Space3) := 1 - cutoff p
  have hCutoff (n : ℕ) : ContDiff ℝ n (cutoff : Space3 → ℝ) := cutoff.contDiff
  have hHigh (n : ℕ) : ContDiff ℝ n high := contDiff_const.sub (hCutoff n)
  have hCutoffZero (p : Space3) (hp : 1 ≤ ‖p‖) : cutoff p = 0 :=
    cutoff.zero_of_le_dist (by simpa [cutoff] using hp)
  have hHighZero (p : Space3) (hp : ‖p‖ ≤ 1/2) : high p = 0 := by
    have hOne := cutoff.one_of_mem_closedBall
      (by simpa [cutoff, Metric.mem_closedBall] using hp)
    simp only [high, hOne, sub_self]
  have hHighAbs (p : Space3) : |high p| ≤ 1 := by
    change |1 - cutoff p| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr cutoff.le_one)]
    exact sub_le_self _ cutoff.nonneg
  let costLow := Real.sqrt 2 ^ m
  let energyFloor := Real.sqrt (c.hbar * (1/2))
  have hFloor : 0 < energyFloor := Real.sqrt_pos.mpr (mul_pos c.quantum (by norm_num))
  let costHigh := energyFloor⁻¹
  have hCostLow : 0 ≤ costLow := pow_nonneg (Real.sqrt_nonneg _) _
  have hCostHigh : 0 ≤ costHigh := inv_nonneg.mpr hFloor.le
  refine ⟨max costLow (costHigh + 1),
    (add_pos_of_nonneg_of_pos hCostHigh zero_lt_one).trans_le (le_max_right _ _), ?_⟩
  intro f hf
  let g := weightedAmp f cutoff
  let h := weightedAmp f high
  have hg : Annular g := annular_weight_away hf fun n _ _ => (hCutoff n).contDiffAt
  have hh : Annular h := annular_weight_away hf fun n _ _ => (hHigh n).contDiffAt
  have hEnergy : Amplitude (toEnergy c f) := (stationAnnularEnergy c hf).1
  have hEnergyNorm : 0 ≤ normAmp (toEnergy c f) := Real.sqrt_nonneg _
  have hCommute (w : Space3 → ℝ) :
      toEnergy c (weightedAmp f w) = weightedAmp (toEnergy c f) w := by
    funext p
    exact smul_comm (Real.sqrt (c.hbar * ‖p‖)) (w p) (f p)
  refine ⟨g, h, hg, hh, ?_, ?_, ?_, ?_, ?_⟩
  · funext p
    change f p = cutoff p • f p + (1 - cutoff p) • f p
    rw [← add_smul, add_sub_cancel, one_smul]
  · intro p hp
    simp only [g, weightedAmp, hCutoffZero p hp, zero_smul]
  · intro p hp
    simp only [h, weightedAmp, hHighZero p hp, zero_smul]
  · let lowWeight (p : Space3) := bracket p ^ m * cutoff p
    have hMeas : Measurable lowWeight :=
      ((bracket_contDiff 0).continuous.pow m).measurable.mul (hCutoff 0).continuous.measurable
    have hBound (p : Space3) : |lowWeight p| ≤ costLow := by
      by_cases hp : 1 ≤ ‖p‖
      · simpa only [lowWeight, hCutoffZero p hp, mul_zero, abs_zero] using hCostLow
      · have hBracket : bracket p ≤ Real.sqrt 2 := by
          unfold bracket
          apply Real.sqrt_le_sqrt
          have hSq := (sq_le_sq₀ (norm_nonneg p) zero_le_one).mpr (le_of_not_ge hp)
          nlinarith only [hSq]
        have hPower : 0 ≤ bracket p ^ m := pow_nonneg (Real.sqrt_nonneg _) _
        change |bracket p ^ m * cutoff p| ≤ costLow
        rw [abs_of_nonneg (mul_nonneg hPower cutoff.nonneg)]
        exact (mul_le_of_le_one_right hPower cutoff.le_one).trans
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket m)
    have hWeighted : xWeight m (toEnergy c g) = weightedAmp (toEnergy c f) lowWeight := by
      change xWeight m (toEnergy c (weightedAmp f cutoff)) = _
      rw [hCommute]
      funext p
      exact smul_smul _ _ _
    rw [xNorm, hWeighted]
    exact (normAmp_weighted_le hEnergy hMeas hCostLow hBound).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hEnergyNorm)
  · -- Bound the inverse energy multiplier by clipping its radial argument at the plateau.
    let root (p : Space3) := Real.sqrt (c.hbar * max (1/2) ‖p‖)
    let highWeight (p : Space3) := high p * (root p)⁻¹
    have hRoot (p : Space3) : energyFloor ≤ root p :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_left _ _) c.quantum.le)
    have hRootPos (p : Space3) : 0 < root p := hFloor.trans_le (hRoot p)
    have hRootMeas : Measurable root := by
      dsimp only [root]
      fun_prop
    have hWeightBound (p : Space3) : |highWeight p| ≤ costHigh := by
      have hi : 0 ≤ (root p)⁻¹ := inv_nonneg.mpr (hRootPos p).le
      change |high p * (root p)⁻¹| ≤ costHigh
      rw [abs_mul, abs_of_nonneg hi]
      exact (mul_le_of_le_one_left hi (hHighAbs p)).trans
        ((inv_le_inv₀ (hRootPos p) hFloor).mpr (hRoot p))
    have hWeighted : h = weightedAmp (toEnergy c f) highWeight := by
      funext p
      change high p • f p = (high p * (root p)⁻¹) • (Real.sqrt (c.hbar * ‖p‖) • f p)
      by_cases hp : ‖p‖ ≤ 1/2
      · simp only [hHighZero p hp, zero_mul, zero_smul]
      · have hEq : root p = Real.sqrt (c.hbar * ‖p‖) := by
          change Real.sqrt (c.hbar * max (1/2) ‖p‖) = _
          rw [max_eq_right (le_of_not_ge hp)]
        rw [← hEq, mul_smul, inv_smul_smul₀ (hRootPos p).ne']
    have hMeas : Measurable high := (hHigh 0).continuous.measurable
    have hAmpBound : normAmp h ≤ costHigh * normAmp (toEnergy c f) := by
      rw [hWeighted]
      exact normAmp_weighted_le hEnergy (hMeas.mul hRootMeas.inv) hCostHigh hWeightBound
    have hEnergyBound : normAmp (toEnergy c h) ≤ 1 * normAmp (toEnergy c f) := by
      change normAmp (toEnergy c (weightedAmp f high)) ≤ _
      rw [hCommute]
      exact normAmp_weighted_le hEnergy hMeas zero_le_one hHighAbs
    calc
      _ ≤ costHigh * normAmp (toEnergy c f) + 1 * normAmp (toEnergy c f) :=
        add_le_add hAmpBound hEnergyBound
      _ = (costHigh + 1) * normAmp (toEnergy c f) := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hEnergyNorm

end QG.Scalar.Measurements.Stations
