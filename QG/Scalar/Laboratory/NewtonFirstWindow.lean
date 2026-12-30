import QG.Spectral.Core

/-! The centered first graph controls truncation to a positive energy window. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- The discarded norm is bounded by the centered residual divided by the
distance to the edge of the window. The retained graph keeps the same
residual bound. -/
theorem newton_first_window {H : Hilbert} {E : Spectrum H} {t : ℝ} (ht : 0 < t)
    {v y : H.E} (hy : Graph E.operator v y) :
    let P := E.P (Set.Icc (t/2) (2*t))
    ‖v - P v‖ ≤ 2/t * ‖y - t • v‖ ∧
      Graph E.operator (P v) (P y) ∧ ‖P y - t • P v‖ ≤ ‖y - t • v‖ := by
  intro P
  let B := Icc (t/2) (2*t)
  let g (e : ℝ) : ℂ := (e - t : ℝ)
  have hB : MeasurableSet B := measurableSet_Icc
  have hg : Measurable g := (measurable_id.sub_const t).complex_ofReal
  have hCentered : Graph (E.mult g) v (y - t • v) := by
    simpa only [g, ← sub_eq_add_neg, neg_smul] using (shiftGraph E (-t) v y).mpr hy
  have hConstant : 0 ≤ 2/t := div_nonneg zero_le_two ht.le
  refine ⟨?_, projectionGraph hB freqMeas hy, ?_⟩
  · have hGap (e : ℝ) (he : e ∉ B) : t/2 ≤ |e - t| := by
      by_contra! hSmall
      obtain ⟨hLo, hHi⟩ := abs_lt.mp hSmall
      exact he ⟨by linarith, by linarith⟩
    have hDom (e : ℝ) : ‖ind Bᶜ e‖ ≤ (2/t) * ‖g e‖ := by
      by_cases he : e ∈ B
      · simp only [show ind Bᶜ e = 0 by simp [ind, he], norm_zero]
        exact mul_nonneg hConstant (norm_nonneg _)
      · simp only [show ind Bᶜ e = 1 by simp [ind, he], norm_one, g,
          Complex.norm_real, Real.norm_eq_abs]
        rw [div_mul_eq_mul_div, le_div_iff₀ ht, one_mul]
        linarith [hGap e he]
    obtain ⟨z, hz, hzN⟩ :=
      graphOfDomination (indBB hB.compl).1 hg hCentered hConstant (Eventually.of_forall hDom)
    have hKeep : Graph (E.mult (ind B)) v (P v) := by
      change Graph (E.mult (ind B)) v (E.P B v)
      rw [← boundedInd E hB]
      exact graphBounded E (indBB hB) v
    have hSum := graphAdd (indBB hB).1 (indBB hB.compl).1 hKeep hz
    have hInd : ind B + ind Bᶜ = (1 : ℝ → ℂ) := by
      funext e
      by_cases he : e ∈ B <;> simp [ind, he]
    rw [hInd] at hSum
    have hDiff : v - P v = z :=
      sub_eq_iff_eq_add.mpr ((graphUnique hSum (graphOne E v)).symm.trans (add_comm _ _))
    rw [hDiff]
    exact hzN
  · have hSmul : P (t • v) = t • P v := (P.restrictScalars ℝ).map_smul t v
    rw [← hSmul, ← map_sub]
    exact Events.contract ⟨E.P, E.unit, E.symm, E.inter⟩ hB (y - t • v)

end QG.Scalar.Laboratory
