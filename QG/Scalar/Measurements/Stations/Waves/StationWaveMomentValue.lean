import QG.Scalar.Measurements.Stations.Variation.StationChangeCurl

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local instance stationWaveMomentFiniteSolid : IsFiniteMeasure solid := by unfold solid; infer_instance

/-- A bounded angular field has a uniformly controlled odd curl moment. -/
theorem stationWaveMomentValue :
    ∃ C ≥ (0:ℝ), ∀ {v : Axis → Space3 → ℂ} {M : ℝ}, 0 ≤ M →
    (∀ i, ∀ a : Angle, ‖v i a.val‖ ≤ M) →
    ∀ m : ModeIndex, m.type = .odd →
      ‖∫ a : Angle, ∑ i : Axis,
        v i a.val * (oddCurl (modes.atMode m) a.val i : ℂ) ∂solid‖ ≤
      C * angular m * M := by
  let mass := solid.real Set.univ
  let count : ℝ := Fintype.card Axis
  have hmass : 0 ≤ mass := measureReal_nonneg
  have hcount : 0 ≤ count := Nat.cast_nonneg _
  refine ⟨mass * count + 1, by positivity, ?_⟩
  intro v M hM hv m hm
  have hdeg : (2 : ℝ) ≤ m.degree := by exact_mod_cast m.high (by simp [hm])
  have hAngular : 1 ≤ angular m := by
    unfold angular
    nlinarith [sq_nonneg ((m.degree : ℝ) - 2)]
  let curl (a : Angle) (i : Axis) := oddCurl (modes.atMode m) a.val i
  let energy (a : Angle) := ∑ i : Axis, (curl a i)^2
  have hOdd : ∀ j ∈ ({m} : Finset ModeIndex), j.type = .odd := by
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact hm
  have hEnergy : (∫ a, energy a ∂solid) = angular m := by
    simpa [energy, curl] using stationChange_curl modes {m} hOdd (fun _ => 1)
  have hInt : Integrable energy solid := by
    by_contra hn
    rw [integral_undef hn] at hEnergy
    linarith
  have hConst : Integrable (fun _ : Angle => count) solid := integrable_const _
  have hPoint (a : Angle) :
      ‖∑ i : Axis, v i a.val * (curl a i : ℂ)‖ ≤ M * (count + energy a) := by
    calc
      _ ≤ ∑ i : Axis, ‖v i a.val * (curl a i : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Axis, M * (1 + (curl a i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (hv i a) ?_ (abs_nonneg _) hM
        rw [abs_le]
        constructor
        · nlinarith [sq_nonneg (curl a i + 1)]
        · nlinarith [sq_nonneg (curl a i - 1)]
      _ = M * (count + energy a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [count, energy]
  calc
    _ ≤ ∫ a : Angle, M * (count + energy a) ∂solid :=
      norm_integral_le_of_norm_le ((hConst.add hInt).const_mul M) (ae_of_all _ hPoint)
    _ = M * (mass * count + angular m) := by
      rw [integral_const_mul, integral_add hConst hInt, hEnergy, integral_const, smul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm M]
      refine mul_le_mul_of_nonneg_right ?_ hM
      rw [add_mul, one_mul]
      exact add_le_add_left (le_mul_of_one_le_right (mul_nonneg hmass hcount) hAngular) _

end QG.Scalar.Measurements.Stations
