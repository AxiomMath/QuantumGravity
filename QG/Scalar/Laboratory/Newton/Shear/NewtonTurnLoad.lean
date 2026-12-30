import QG.Scalar.Integration.Propagation.RegisteredJointWeyl

/-! A bounded order-one label gives a common constant for the two load
quantities entering the Newton turn. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private jointWeight_budget from QG.Scalar.Integration.Propagation.RegisteredJointWeyl

set_option autoImplicit false

/-- The joint coherent mean plus one and the squared energy amplitude
are bounded in terms of the order-one label norm alone. -/
theorem newton_turn_load (c : Constants) {R : ℝ} (hR : 0 ≤ R) :
    ∃ A > (0:ℝ), ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 1) f) ≤ R →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A ∧
        normAmp (toEnergy c f)^2 ≤ A := by
  have hc : 0 ≤ 1 + c.hbar := add_nonneg zero_le_one c.quantum.le
  refine ⟨1 + (1 + c.hbar)*R^2, add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hc (sq_nonneg _)), ?_⟩
  intro f hf hfW hBound
  have hfNorm : normAmp f ≤ R := by
    have hDom (k : Space3) : |(1:ℝ)| ≤ 1 * |labelWeight 1 k| := by
      rw [abs_one, one_mul, abs_of_nonneg (labelWeight_nonneg _ _)]
      exact labelWeight_ge_one _ _
    have h := (weightAmp_budget (w := fun _ => 1) hf measurable_const (hfW 1)
      zero_le_one hDom).2
    have he : weightAmp (fun _ => 1) f = f := by
      funext k
      change (1:ℂ) • f k = f k
      exact one_smul _ _
    rw [he, one_mul] at h
    exact h.trans hBound
  obtain ⟨hω,hωNorm⟩ := jointWeight_budget c.quantum hf (le_refl 1) (hfW 1)
  have hMean : (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re ≤
      (1+c.hbar)*R^2 := by
    calc
      _ ≤ ‖pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ normAmp f * normAmp (weightAmp (fun k => c.hbar * ‖k‖ + 1) f) := pair_bound hf hω
      _ ≤ R * ((1+c.hbar) * R) := mul_le_mul hfNorm
        (hωNorm.trans (mul_le_mul_of_nonneg_left hBound hc)) (Real.sqrt_nonneg _) hR
      _ = _ := by ring
  have hEnergy : normAmp (toEnergy c f) ≤ Real.sqrt c.hbar * R := by
    let w (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
    have hw : Measurable w := by
      unfold w
      fun_prop
    have hDom (k : Space3) : |w k| ≤ Real.sqrt c.hbar * |labelWeight 1 k| := by
      change |Real.sqrt (c.hbar * ‖k‖)| ≤ Real.sqrt c.hbar * |labelWeight 1 k|
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (labelWeight_nonneg 1 k),
        Real.sqrt_mul c.quantum.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      calc
        Real.sqrt ‖k‖ ≤ 1 + ‖k‖ := by
          apply Real.sqrt_le_iff.mpr
          exact ⟨by positivity, by nlinarith [sq_nonneg ‖k‖, norm_nonneg k]⟩
        _ ≤ labelWeight 1 k := by
          unfold labelWeight
          rw [pow_one]
          exact le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    change normAmp (weightAmp w f) ≤ Real.sqrt c.hbar * R
    exact (weightAmp_budget hf hw (hfW 1) (Real.sqrt_nonneg _) hDom).2.trans
      (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _))
  constructor
  · exact (add_le_add hMean le_rfl).trans_eq (add_comm _ _)
  · calc
      _ ≤ (Real.sqrt c.hbar * R)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hEnergy 2
      _ = c.hbar * R^2 := by rw [mul_pow, Real.sq_sqrt c.quantum.le]
      _ ≤ 1 + (1+c.hbar) * R^2 := by linarith only [sq_nonneg R]

end QG.Scalar.Laboratory
