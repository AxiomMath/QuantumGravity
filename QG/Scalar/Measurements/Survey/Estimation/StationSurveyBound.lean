import QG.Scalar.Measurements.Survey.Estimation.SurveyAccuracy

/-! A uniform cost for pilot readings at any positive calibration floor. -/

open MeasureTheory

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}

open private rms_le_affine prior_first_abs_le
  from QG.Scalar.Measurements.Survey.Estimation.SurveyAccuracy

/-- The cost is Borel on all real calibrations, and on the positive
floor its bound uses only the prior radius, centre, and denominators. -/
theorem stationSurveyBound (P : Prior e χ b H) {k : ℝ} (hk : 0 < k) :
    ∃ D ≥ (0:ℝ), ∀ {w : Field x} {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C)
      (σ : State x.H) (β : P.box),
      let cost := fun G : ℝ =>
        T.rms σ (fun y => y.val.1/(Real.pi*G) - β.val.1/(Real.pi*c.G))
      Measurable cost ∧ ∀ G ≥ k, cost G ≤ D := by
  let M := P.center.1 + P.radius
  let D := M / (Real.pi*k) + M / (Real.pi*c.G)
  have hM : 0 ≤ M := add_nonneg (P.positive.1.trans P.positive.2.1).le P.positive.1.le
  have hkDen : 0 < Real.pi*k := mul_pos Real.pi_pos hk
  have hCDen : 0 < Real.pi*c.G := mul_pos Real.pi_pos c.gravity
  have hD : 0 ≤ D := add_nonneg (div_nonneg hM hkDen.le) (div_nonneg hM hCDen.le)
  refine ⟨D, hD, ?_⟩
  intro w N L C T σ β
  constructor
  · dsimp only [PilotPlan.rms]
    apply Measurable.sqrt
    refine Finset.measurable_sum _ fun r _ => ?_
    have hDen : Measurable (fun G : ℝ => Real.pi*G) := measurable_const.mul measurable_id
    have hRead (y : P.box) :
        Measurable (fun G : ℝ => y.val.1/(Real.pi*G) - β.val.1/(Real.pi*c.G)) :=
      (measurable_const.div hDen).sub measurable_const
    exact measurable_const.mul ((hRead (T.estimate r)).pow_const 2)
  · intro G hG
    have hDenLe : Real.pi*k ≤ Real.pi*G := mul_le_mul_of_nonneg_left hG Real.pi_pos.le
    have hDen : 0 < Real.pi*G := hkDen.trans_le hDenLe
    have hPoint (y : P.box) :
        |y.val.1/(Real.pi*G) - β.val.1/(Real.pi*c.G)| ≤ D := by
      have hFirst : |y.val.1/(Real.pi*G)| ≤ M/(Real.pi*k) := by
        rw [abs_div, abs_of_pos hDen]
        exact div_le_div₀ hM (prior_first_abs_le y) hkDen hDenLe
      have hSecond : |β.val.1/(Real.pi*c.G)| ≤ M/(Real.pi*c.G) := by
        rw [abs_div, abs_of_pos hCDen]
        exact div_le_div_of_nonneg_right (prior_first_abs_le β) hCDen.le
      calc
        _ ≤ |y.val.1/(Real.pi*G)| + |β.val.1/(Real.pi*c.G)| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (y.val.1/(Real.pi*G)) (-(β.val.1/(Real.pi*c.G)))
        _ ≤ _ := add_le_add hFirst hSecond
    have hBound := rms_le_affine (T := T) (a := 0) (d := D) (g := fun _ => 0)
      (f := fun y => y.val.1/(Real.pi*G) - β.val.1/(Real.pi*c.G)) σ le_rfl hD
      (fun y => by simpa only [zero_mul, zero_add] using hPoint y)
    simpa only [zero_mul, zero_add] using hBound

end QG.Scalar.Measurements.Stations
