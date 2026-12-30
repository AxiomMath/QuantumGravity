import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationNormalizer
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationMultiplier

/-! The installed gate uses the same two weighted occupations and square cap
as the dyadic energy estimate. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Canonical.RadialDelay Canonical.CellRegion
open QG.Scalar.Scattering.ParticleCalibration

theorem responseCalibrationWidth_eq_clog (stage : ℕ) :
    responseCalibrationWidth stage = Nat.clog 2 (stage^128) := by
  have hlog := Real.logb_pow (2 : ℝ) (stage : ℝ) 128
  norm_num only [Nat.cast_ofNat] at hlog
  rw [responseCalibrationWidth, ← hlog, ← Nat.cast_pow]
  exact Real.natCeil_logb_natCast 2 (stage^128)

theorem responseCalibrationRetainedBand_eq (stage : ℕ) :
    responseCalibrationRetainedBand stage = unitBand stage := by
  simp only [responseCalibrationRetainedBand, unitBand, width, responseCalibrationWidth_eq_clog]

private theorem calibrationInstalled_weight (c : Constants) (d : ℕ) (k : Space3) :
    c.hbar * min 1 ‖r d • k‖ / (r d)^2 =
      c.hbar * min ‖k‖ (r d)⁻¹ / (r d) := by
  have hd : 0 < r d := by unfold r; positivity
  have hmin : r d * min ‖k‖ (r d)⁻¹ = min 1 ‖r d • k‖ := by
    rw [mul_min_of_nonneg _ _ hd.le, mul_inv_cancel₀ hd.ne', norm_smul, Real.norm_of_nonneg hd.le,
      min_comm]
  rw [← hmin]
  field_simp

theorem responseCalibrationReadings_eq (c : Constants) (d stage n : ℕ) (k : Shell n) :
    (responseCalibrationReadings c (r d) stage).value n k =
      (qBand c d stage k, qGlobal c d k, sigma c d stage k) := by
  have hB (p : Space3) : r d • p ∈ responseCalibrationRetainedBand stage ↔
      p ∈ band d stage := by
    rw [responseCalibrationRetainedBand_eq]
    rfl
  let B : Set Space3 := (fun p : Space3 => r d • p) ⁻¹' responseCalibrationRetainedBand stage
  let U (p : Space3) : ℝ := c.hbar * min 1 ‖r d • p‖ / (r d)^2
  let V (p : Space3) : ℝ := c.hbar * min ‖p‖ (r d)⁻¹
  let Q (p : Space3) : ℝ := (c.hbar * ‖p‖)^2
  change (∑ i, B.indicator U (k i), ∑ i, U (k i), ∑ i, B.indicator Q (k i)) =
    ((∑ i, if k i ∈ band d stage then V (k i) else 0) / r d, (∑ i, V (k i)) / r d,
      ∑ i, if k i ∈ band d stage then Q (k i) else 0)
  have hU (p : Space3) : U p = V p / r d := calibrationInstalled_weight c d p
  have hmem (p : Space3) : p ∈ B ↔ p ∈ band d stage := hB p
  rw [Finset.sum_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : k i ∈ B
    · rw [indicator_of_mem hi, ite_eq_left ((hmem _).mp hi), hU]
    · rw [indicator_of_notMem hi, ite_eq_right (mt (hmem _).mpr hi), zero_div]
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => hU _
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : k i ∈ B
      · rw [indicator_of_mem hi, ite_eq_left ((hmem _).mp hi)]
      · rw [indicator_of_notMem hi, ite_eq_right (mt (hmem _).mpr hi)]

theorem responseCalibration_gateValue (c : Constants) (W : Windows) (start D : ℝ)
    (d n : ℕ) (k : Shell n) :
    (gateValue c W start D d k : ℂ) =
      if k ∉ windowSet c W n ∧ ¬carrier c W start k then
        responseCalibrationCappedSymbol Scattering.step (W.stage (r d)) D
          ((responseCalibrationReadings c (r d) (W.stage (r d))).value n k)
      else 0 := by
  rw [responseCalibrationReadings_eq]
  simp only [r]
  by_cases h : k ∉ windowSet c W n ∧ ¬carrier c W start k
  · rw [ite_eq_left h]
    by_cases hD : sigma c d (W.stage (2^d)) k ≤ D^2
    · rw [gateValue, ite_eq_left ⟨h.1, h.2, hD⟩]
      simp only [responseCalibrationCappedSymbol, hD, ite_true,
        responseCalibrationNormalizer, normalizer, beta]
    · have hn : ¬(k ∉ windowSet c W n ∧ ¬carrier c W start k ∧
          sigma c d (W.stage (2^d)) k ≤ D^2) := fun h' => hD h'.2.2
      rw [gateValue, ite_eq_right hn]
      simp [responseCalibrationCappedSymbol, hD]
  · have hn : ¬(k ∉ windowSet c W n ∧ ¬carrier c W start k ∧
        sigma c d (W.stage (2^d)) k ≤ D^2) := fun h' => h ⟨h'.1, h'.2.1⟩
    rw [gateValue, ite_eq_right hn, ite_eq_right h, Complex.ofReal_zero]

end QG.Scalar.Fields
