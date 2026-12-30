import QG.Scalar.Fields.Flight.Time.FlightFrameRestore

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem flight_frame_cut_graph (c : Constants) {l : ℝ} (hl : 1 ≤ l)
    {z : Amp} (hz : Amplitude z) :
    xNorm 4 (toEnergy c ({k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator z)) ≤
      (16 * Real.sqrt c.hbar) * l^18 * normAmp z := by
  let S : Set Space3 := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  let f : Amp := toEnergy c (S.indicator z)
  let w : Space3 → ℝ := S.indicator fun k => ScalarModel.bracket k ^ 4
  obtain ⟨hSmooth, hBare⟩ := (flight_frame_plane c hl).1 hz
  have hf : Amplitude f := by
    have hZero : xWeight 0 f = f := by
      funext k
      simp [xWeight, weightedAmp]
    rw [← hZero]
    exact hSmooth 0
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hw : Measurable w := by
    apply Measurable.indicator _ hS
    unfold ScalarModel.bracket
    fun_prop
  have hPrice : 0 ≤ 16 * l ^ 16 := by positivity
  have hBound (k : Space3) : |w k| ≤ 16 * l ^ 16 := by
    by_cases hk : k ∈ S
    · have hBracket : ScalarModel.bracket k ≤ 1 + ‖k‖ := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨by positivity, by nlinarith [norm_nonneg k]⟩
      have hUpper : ‖k‖ ≤ l ^ 4 := hk.2
      have hScale : 1 ≤ l ^ 4 := one_le_pow₀ hl
      have hBracket' : ScalarModel.bracket k ≤ 2 * l ^ 4 := hBracket.trans (by linarith)
      rw [show w k = ScalarModel.bracket k ^ 4 from indicator_of_mem hk _,
        abs_of_nonneg (by unfold ScalarModel.bracket; positivity)]
      calc
        _ ≤ (2 * l ^ 4) ^ 4 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket' _
        _ = _ := by ring
    · simpa only [w, indicator_of_notMem hk, abs_zero] using hPrice
  have hWeight : xWeight 4 f = weightedAmp f w := by
    funext k
    by_cases hk : k ∈ S <;> simp [xWeight, weightedAmp, w, f, toEnergy, hk]
  change xNorm 4 f ≤ _
  rw [xNorm, hWeight]
  calc
    _ ≤ (16 * l ^ 16) * normAmp f := normAmp_weighted_le hf hw hPrice hBound
    _ ≤ (16 * l ^ 16) * (Real.sqrt c.hbar * l ^ 2 * normAmp z) :=
      mul_le_mul_of_nonneg_left hBare hPrice
    _ = _ := by ring

end QG.Scalar.Fields
