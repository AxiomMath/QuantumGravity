import QG.Scalar.Measurements.Stations.Rays.StationCutMode

/-! Preservation of the compact skew pairing under the radial lowering map. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationRayPairStep {t : ℝ} (ht : 0 < t) (n : ℕ) {a b A B q p Q P : ℝ → ℝ}
    (ha : StationCutRegular t a b) (hA : StationCutRegular t A B)
    (hq : StationCutRegular t q p) (hQ : StationCutRegular t Q P)
    (h₀ : q t = 0) (h₁ : Q t = 0)
    (h : ∀ r > (0:ℝ), -deriv A r + ((n:ℝ)+1)*(A r/r) = b r ∧
        B r = -deriv a r - ((n:ℝ)+1)*(a r/r))
    (k : ∀ r > (0:ℝ), -deriv Q r + ((n:ℝ)+1)*(Q r/r) = p r ∧
        P r = -deriv q r - ((n:ℝ)+1)*(q r/r)) :
    (∫ r in (0:ℝ)..t, q r * b r - p r * a r) =
      ∫ r in (0:ℝ)..t, Q r * B r - P r * A r := by
  let F (r : ℝ) := q r * b r - p r * a r
  let G (r : ℝ) := Q r * B r - P r * A r
  let boundary (r : ℝ) := Q r * a r - q r * A r
  have hContinuous {u v : ℝ → ℝ} (hu : StationCutRegular t u v) : ContinuousOn u (Icc 0 t) :=
    fun r hr => (hu.1 r hr).continuousAt.continuousWithinAt
  have hBoundary : ContinuousOn boundary (Icc 0 t) :=
    ((hContinuous hQ).mul (hContinuous ha)).sub ((hContinuous hq).mul (hContinuous hA))
  have hF : IntervalIntegrable F volume 0 t :=
    (((hContinuous hq).mul ha.2.2).sub (hq.2.2.mul (hContinuous ha))).intervalIntegrable_of_Icc ht.le
  have hG : IntervalIntegrable G volume 0 t :=
    (((hContinuous hQ).mul hA.2.2).sub (hQ.2.2.mul (hContinuous hA))).intervalIntegrable_of_Icc ht.le
  have hDeriv (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt boundary (F r - G r) r := by
    have hr' : r ∈ Icc 0 t := Ioo_subset_Icc_self hr
    have hDa := (ha.1 r hr').differentiableAt_one.hasDerivAt
    have hDA := (hA.1 r hr').differentiableAt_one.hasDerivAt
    have hDq := (hq.1 r hr').differentiableAt_one.hasDerivAt
    have hDQ := (hQ.1 r hr').differentiableAt_one.hasDerivAt
    refine ((hDQ.mul hDa).sub (hDq.mul hDA)).congr_deriv ?_
    obtain ⟨hb, hB⟩ := h r hr.1
    obtain ⟨hp, hP⟩ := k r hr.1
    dsimp only [F, G]
    rw [← hb, hB, ← hp, hP]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hBoundary hDeriv (hF.sub hG)
  rw [intervalIntegral.integral_sub hF hG, show boundary t = 0 by simp [boundary, h₀, h₁],
    show boundary 0 = 0 by simp [boundary, hq.2.1, hQ.2.1], sub_zero] at hFTC
  exact sub_eq_zero.mp hFTC

end QG.Scalar.Measurements.Stations
