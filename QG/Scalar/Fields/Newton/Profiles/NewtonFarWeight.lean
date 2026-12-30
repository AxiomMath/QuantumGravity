import QG.Spectral.Powers

/-! A centred moment controls the energy on the complement of the incident band. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- The sixteenth centred moment bounds the free graph output off the closed
incident band. -/
theorem newton_far_weight {H : Hilbert} {E : Spectrum H} {t : ℝ} (ht : 0 < t)
    {v w y : H.E} (hw : Graph E.operator v w)
    (hy : Graph (E.mult fun e => ((e - t : ℝ) : ℂ) ^ 16) v y) :
    ‖w - E.P (Icc (t / 2) (2 * t)) w‖ ≤ 2 * ((t / 2) ^ 15)⁻¹ * ‖y‖ := by
  let B := Icc (t / 2) (2 * t)
  let moment (e : ℝ) : ℂ := ((e - t : ℝ) : ℂ) ^ 16
  have hB : MeasurableSet B := measurableSet_Icc
  have hMoment : Measurable moment := by unfold moment; fun_prop
  have hScale : 0 < (t / 2) ^ 15 := by positivity
  have hConstant : 0 ≤ 2 * ((t / 2) ^ 15)⁻¹ := by positivity
  have hDomination (e : ℝ) : ‖(ind Bᶜ * freq) e‖ ≤ 2 * ((t / 2) ^ 15)⁻¹ * ‖moment e‖ := by
    by_cases he : e ∈ B
    · simp only [Pi.mul_apply, show ind Bᶜ e = 0 by simp [ind, he], zero_mul, norm_zero]
      exact mul_nonneg hConstant (norm_nonneg _)
    · have hOutside : e < t / 2 ∨ 2 * t < e := by
        change ¬ (t / 2 ≤ e ∧ e ≤ 2 * t) at he
        simpa only [not_le] using not_and_or.mp he
      have hBounds : t / 2 ≤ |e - t| ∧ |e| ≤ 2 * |e - t| := by
        rcases hOutside with hlo | hhi
        · rw [abs_of_nonpos (by linarith : e - t ≤ 0)]
          exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · rw [abs_of_nonneg (by linarith : 0 ≤ e - t), abs_of_nonneg (by linarith : 0 ≤ e)]
          exact ⟨by linarith, by linarith⟩
      simp only [Pi.mul_apply, show ind Bᶜ e = 1 by simp [ind, he], one_mul, freq, moment,
        norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc
        |e| ≤ 2 * |e - t| := hBounds.2
        _ = (2 * ((t / 2) ^ 15)⁻¹) * ((t / 2) ^ 15 * |e - t|) := by
          rw [show (2 * ((t / 2) ^ 15)⁻¹) * ((t / 2) ^ 15 * |e - t|) =
            2 * (((t / 2) ^ 15)⁻¹ * (t / 2) ^ 15) * |e - t| by ring,
            inv_mul_cancel₀ hScale.ne', mul_one]
        _ ≤ (2 * ((t / 2) ^ 15)⁻¹) * (|e - t| ^ 15 * |e - t|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hBounds.1 15) (abs_nonneg _)) hConstant
        _ = _ := by rw [← pow_succ]
  change Graph (E.mult moment) v y at hy
  obtain ⟨z, hz, hzNorm⟩ :=
    graphOfDomination ((indBB hB.compl).1.mul freqMeas) hMoment hy hConstant
      (Filter.Eventually.of_forall hDomination)
  change Graph (E.mult freq) v w at hw
  have hProjected := boundedAfterGraph freqMeas (indBB hB.compl) hw
  rw [boundedInd E hB.compl] at hProjected
  rw [graphUnique hz hProjected] at hzNorm
  have hInd : ind B + ind Bᶜ = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ∈ B <;> simp [ind, he]
  have hSplit : E.P B w + E.P Bᶜ w = w := by
    have hSum := graphAdd (indBB hB).1 (indBB hB.compl).1
      (graphBounded E (indBB hB) w) (graphBounded E (indBB hB.compl) w)
    rw [hInd, boundedInd E hB, boundedInd E hB.compl] at hSum
    exact graphUnique hSum (graphOne E w)
  have hOff : w - E.P B w = E.P Bᶜ w :=
    sub_eq_iff_eq_add.mpr (by rw [add_comm, hSplit])
  change ‖w - E.P B w‖ ≤ _
  rw [hOff]
  exact hzNorm

end QG.Scalar.Fields
