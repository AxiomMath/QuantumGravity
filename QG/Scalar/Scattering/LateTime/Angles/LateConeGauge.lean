import QG.Scalar.Scattering.LateTime.Angles.LateConeArea

/-! Squared integral of the angular cutoff gauge on the unit-rest product. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

open ScalarModel

/-- The gauge is one on any of the bad cone sets and η elsewhere. -/
def lateConeGauge (η : ℝ) (z : Shell 2 × Shell 3) : ℝ :=
  if ∃ a, z ∈ lateConeBad η a then 1 else η

theorem measurable_lateConeGauge (η : ℝ) : Measurable (lateConeGauge η) := by
  unfold lateConeGauge
  apply Measurable.ite _ measurable_const measurable_const
  rw [show {z | ∃ a, z ∈ lateConeBad η a} = ⋃ a, lateConeBad η a by
    ext z
    exact mem_iUnion.symm]
  exact MeasurableSet.iUnion (measurableSet_lateConeBad η)

/-- The union of the three bad cone sets contributes at most linearly in η. -/
theorem late_cone_gauge : ∃ C ≥ (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1,
    (∫⁻ z, ENNReal.ofReal (lateConeGauge η z ^ 2)
      ∂(occupationRestMeasure 0).prod (occupationRestMeasure 1)) ≤ ENNReal.ofReal (C * η) := by
  let _ : IsFiniteMeasure (occupationRestMeasure 0) := finite_occupationRestMeasure 0
  let _ : IsFiniteMeasure (occupationRestMeasure 1) := finite_occupationRestMeasure 1
  let ν := (occupationRestMeasure 0).prod (occupationRestMeasure 1)
  let M := ν.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hMrep : ENNReal.ofReal M = ν univ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  obtain ⟨A, hA, hArea⟩ := late_cone_area
  refine ⟨3 * A + M, by positivity, ?_⟩
  intro η hη
  let S := ⋃ a, lateConeBad η a
  have hS : MeasurableSet S := MeasurableSet.iUnion (measurableSet_lateConeBad η)
  have hAη : 0 ≤ A * η := mul_nonneg hA hη.1.le
  have hUnion : ν S ≤ ENNReal.ofReal (3 * (A * η)) := by
    calc
      _ ≤ ∑' a, ν (lateConeBad η a) := measure_iUnion_le _
      _ ≤ ∑ _a : Fin 3, ENNReal.ofReal (A * η) := by
        rw [tsum_fintype]
        exact Finset.sum_le_sum (fun a _ => hArea η hη a)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
  have hηsq : η ^ 2 ≤ η := pow_le_of_le_one hη.1.le hη.2 (by decide : 2 ≠ 0)
  calc
    _ ≤ ∫⁻ z, S.indicator 1 z + ENNReal.ofReal η ∂ν := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ S
      · simp only [lateConeGauge, ite_eq_left (mem_iUnion.mp hz), one_pow, ENNReal.ofReal_one,
          indicator_of_mem hz, Pi.one_apply]
        exact le_self_add
      · simp only [lateConeGauge, ite_eq_right (fun he => hz (mem_iUnion.mpr he)),
          indicator_of_notMem hz, zero_add]
        exact ENNReal.ofReal_le_ofReal hηsq
    _ = ν S + ENNReal.ofReal η * ν univ := by
      rw [lintegral_add_left (measurable_one.indicator hS), lintegral_indicator_one hS,
        lintegral_const]
    _ ≤ ENNReal.ofReal (3 * (A * η)) + ENNReal.ofReal (η * M) := by
      rw [ENNReal.ofReal_mul hη.1.le, hMrep]
      exact add_le_add_left hUnion _
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hAη) (mul_nonneg hη.1.le hM)]
      congr 1
      ring

end QG.Scalar.Scattering
